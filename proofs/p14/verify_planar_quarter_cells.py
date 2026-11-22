"""Quarter-area sections for the planar phases (1,1) and (2,2)."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

from verify_graded_twofold import conforming_bounds
from verify_planar_rank_two_cells import direct_band,mixture_recipes,pixel_tensor
from verify_planar_tenfold_cells import save_cells


FILE='planar_quarter_cells.npz'
SOFT=Q(1,4)
SOURCES={
    'upper_A2':('A_sM1_cK2',1),'upper_A12':('A_sM1_cK1.2',1),
    'upper_A075':('A_sM1_cK0.75',1),'upper_A05':('A_sM1_cK0.5',1),
    'upper_B06':('B_sM1_cK0.6',2),'upper_B045':('B_sM1_cK0.45',2),
    'upper_B03':('B_sM1_cK0.3',2),'lower_B03':('B_sM-1_cK-0.3',2),
    'lower_B05':('B_sM-1_cK-0.5',2),'lower_B12':('B_sM-1_cK-1.2',2),
}


BOXES={
    'lower_B03':('1.67176062', '1.67185154', '1.63416232', '1.63425712'),
    'lower_B05':('1.69195017', '1.69201209', '1.64276022', '1.64282896'),
    'lower_B12':('1.69221125', '1.69229686', '1.64292440', '1.64302178'),
    'upper_A05':('1.67758967', '1.67775492', '1.64315881', '1.64333424'),
    'upper_A075':('1.66800829', '1.66806414', '1.63714534', '1.63720444'),
    'upper_A12':('1.66684107', '1.66691349', '1.63601048', '1.63608649'),
    'upper_A2':('1.66671613', '1.66675971', '1.63580275', '1.63584786'),
    'upper_B03':('1.69178773', '1.69185905', '1.65167188', '1.65175628'),
    'upper_B045':('1.69067695', '1.69071791', '1.65113097', '1.65117750'),
    'upper_B06':('1.67724200', '1.67730459', '1.64391887', '1.64398078'),
}


REFINED=('lower_B03', 'lower_B05', 'upper_A075', 'upper_A2', 'upper_B045', 'upper_B06')


def bounds(label,refinement=None):
    if refinement is None:
        refinement=4 if label in REFINED else 2
    return conforming_bounds(lambda strain:pixel_tensor(label,strain,2,FILE,SOFT),
                             refinement,2e-6 if refinement==4 else 4e-7)


@lru_cache(maxsize=1)
def recipes():
    from finite_staircase_sections import edge
    from verify_aligned_honeycomb_edge import attained_with_tiles
    soft=(Q(1),Q(1))
    hard=(Q(2),Q(2))
    edges=[edge(2,soft,hard,1-SOFT,statistic=attained_with_tiles,certified_cells=True),
           edge(2,hard,soft,SOFT,statistic=attained_with_tiles,certified_cells=True)]
    # Conforming trials on a honeycomb at the exact minimum and maximum bulk.
    k,lo,hi=edges[0]
    edges[0]=(k,lo,max(hi,Q('1.63554149')))
    k,lo,hi=edges[1]
    edges[1]=(k,min(lo,Q('1.64304861')),hi)
    out=[]
    for upper in (False,True):
        boxes=[tuple(map(Q,row)) for name,row in BOXES.items() if name.startswith('upper')==upper]
        for k,low,high in edges:
            m=high if upper else low
            boxes.append((k,k,m,m))
        out.append(mixture_recipes(boxes,upper))
    return out


@lru_cache(maxsize=1)
def knots():
    bulks={Q(5,3),Q(22,13)}|{Q(s) for row in BOXES.values() for s in row[:2]}
    return [(k,*direct_band(k,*recipes())) for k in sorted(bulks)]


@lru_cache(maxsize=None)
def section(k):
    from finite_staircase_sections import at_bulk
    lo,hi=direct_band(k,*recipes())
    for a,b in zip(knots(),knots()[1:]):
        if a[0]<=k<=b[0]:
            for one,two in ((a,b),(b,a)):
                lo=min(lo,at_bulk(2,(one[0],one[1]),(two[0],two[1]),k))
                hi=max(hi,at_bulk(2,(one[0],one[2]),(two[0],two[2]),k))
            return lo,hi
    raise ValueError('Outside the bulk interval at one quarter of the soft phase')


@lru_cache(maxsize=None)
def outer(k):
    return (83*k-190)/(59*k-130),6*(18*k-29)/(64*k-103)


def check_sections():
    from finite_staircase_sections import attainable_interval,necessary_interval
    from verify_planar_tenfold_cells import coverage
    left,right=Q(5,3),Q(22,13)
    for k,lo,hi in ((Q(217,130),'1.632723','1.638000'),(Q(87,52),'1.634437','1.640819'),
                    (Q(131,78),'1.637291','1.645120'),(Q(263,156),'1.640141','1.648648')):
        a,b=section(k)
        assert a<=Q(lo)<Q(hi)<=b and outer(k)==necessary_interval(2,(1,1),(2,2),SOFT,k)
        # The ordinary section calculator accepts both phase labelings and changes of units.
        aa,bb=attainable_interval(2,(6,6),(3,3),1-SOFT,3*k,certified_cells=True)
        assert aa<=3*a and bb>=3*b
    for t0,t1,share in (('0','1','.828'),('.01','.99','.882'),('.5','1','.9023'),
                        ('.75','1','.9165'),('.9','1','.9515')):
        a=left+Q(t0)*(right-left)
        b=left+Q(t1)*(right-left)
        count=coverage(a,b,Q(share),grid=knots(),inside=section,comparison=outer)
        print('Bulk positions',t0,t1,'guaranteed share',share,'on',count,'intervals',flush=True)


def figure():
    import matplotlib.pyplot as plt
    left,right=Q(5,3),Q(22,13)
    bulk=sorted({left+(right-left)*Q(i,500) for i in range(501)}|{k for k,_,_ in knots()})
    pos,low,high,missing_low,missing_high=[],[],[],[],[]
    for k in bulk:
        a,b=outer(k)
        l,u=section(k)
        pos.append(float((k-left)/(right-left)))
        low.append(float(l)); high.append(float(u))
        missing_low.append(float(100*(l-a)/(b-a)))
        missing_high.append(float(100*(b-u)/(b-a)))
    fig,axes=plt.subplots(1,2,figsize=(9,3.2),layout='constrained')
    for ax in axes:
        ax.spines[['top','right']].set_visible(False)
        ax.set_xlim(0,1)
        ax.set_xlabel('Position across the bulk interval')
    ax=axes[0]
    ax.fill_between(pos,low,high,color='#addaca',label='Certified attainable')
    for i in (0,1):
        ax.plot(pos,[float(outer(k)[i]) for k in bulk],color='#283a4d',lw=1.3,
                label='Coupled bound' if i==0 else None)
    ax.set_ylabel('Effective shear modulus')
    ax.legend(frameon=False,fontsize=8)
    ax=axes[1]
    ax.plot(pos,missing_high,color='#a95922',label='At upper bound')
    ax.plot(pos,missing_low,color='#155f57',label='At lower bound')
    ax.set_ylabel('Unresolved share of shear interval (%)')
    ax.set_ylim(bottom=0)
    ax.legend(frameon=False,fontsize=8)
    fig.savefig(Path(__file__).with_name('planar-quarter-region.png'),dpi=180)
    plt.close(fig)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--import-dir',type=Path)
    cli.add_argument('--edges',action='store_true')
    cli.add_argument('--sections',action='store_true')
    cli.add_argument('--figure',action='store_true')
    cli.add_argument('cells',nargs='*')
    args=cli.parse_args()
    if args.import_dir:
        save_cells(args.import_dir,sources=SOURCES,destination=FILE,prefix='q25r2',soft_fraction=SOFT)
    for name in args.cells:
        (kl,ku),(ml,mu)=bounds(name)
        left,right,low,high=map(float,BOXES[name])
        assert left<=kl<=ku<=right and low<=ml<=mu<=high
        print(name,(kl,ku),(ml,mu),flush=True)
    if args.edges:
        from verify_honeycomb_elasticity import shear_interval
        a=(Q(1),Q(1)); b=(Q(2),Q(2))
        assert shear_interval(a,b,1-SOFT,128)[0]>Q('1.63554149')
        assert shear_interval(b,a,SOFT,128)[1]<Q('1.64304861')
    if args.sections:
        check_sections()
    if args.figure:
        figure()
