// Integer midpoints and Euclidean error radii, in units of 2^-55.
#ifdef NDEBUG
#error "The planar grid certificate requires assertions enabled."
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using Z = int64_t;
using W = __int128_t;
using ExactSum = boost::multiprecision::checked_int256_t;
constexpr int nx=1024, ny=2048;
int dx,dy;
constexpr Z unit=Z(1)<<55;
struct Pair { Z x=0,y=0; };
using Grid=std::vector<Pair>;
std::vector<Pair> roots(ny);

// Leave ample headroom for the next butterfly and all 128-bit products.
Z narrow(W z) {
    assert(z >= -W(64)*unit && z <= W(64)*unit);
    return Z(z);
}
Pair product(Pair a,Pair b) {
    return {narrow((W(a.x)*b.x-W(a.y)*b.y)/unit),
            narrow((W(a.x)*b.y+W(a.y)*b.x)/unit)};
}
int index(int x,int y) { return x*ny+y; }

// Each step is one radix-two butterfly on every pair in an axis.
// In forward mode division by two at each step gives the normalized transform.
Z transform(Grid &a, Z error, bool forward) {
    for (int axis=0; axis<2; ++axis) {
        int n=axis==0 ? ny:nx, stride=axis==0 ? 1:ny, rows=nx*ny/n;
        for (int row=0;row<rows;++row) {
            int start=axis==0 ? row*ny:row;
            for (int i=1,j=0;i<n;++i) {
                int bit=n/2;
                for(; j&bit;bit/=2) j^=bit;
                j^=bit;
                if(i<j) std::swap(a[start+i*stride],a[start+j*stride]);
            }
        }
        for (int size=2;size<=n;size*=2) {
            Z max_input=0;
            for (int row=0;row<rows;++row) {
                int start=axis==0 ? row*ny:row;
                for(int block=0;block<n;block+=size) for(int j=0;j<size/2;++j) {
                    int i=start+(block+j)*stride, k=i+size/2*stride;
                    Pair left=a[i],right=a[k],root=roots[j*(ny/size)];
                    if(forward) root.y=-root.y;
                    max_input=std::max(max_input,std::abs(right.x)+std::abs(right.y));
                    Pair t=product(right,root);
                    int div=forward ? 2:1;
                    a[i]={narrow((W(left.x)+t.x)/div),narrow((W(left.y)+t.y)/div)};
                    a[k]={narrow((W(left.x)-t.x)/div),narrow((W(left.y)-t.y)/div)};
                }
            }
            // Root error <= 4/unit. Complex truncation costs <= 2 units.
            Z bound=(max_input+unit-1)/unit;
            error=2*error+4*bound+2;
            if(forward) error=(error+1)/2+2;
        }
    }
    return error;
}

std::vector<Z> weights(int n,int d) {
    int m=(n-d-2)/4;
    assert(2*(2*m-2)+d<n);
    std::vector<Z> win(n);
    for(int i=1-m;i<m;++i) for(int j=1-m;j<m;++j)
        win[(i+j+n)%n]+=Z(m-std::abs(i))*(m-std::abs(j));
    return win;
}

Z smooth(Grid &a,Z old_error) {
    // Separate the nodal-data error: the nonnegative interpolation has norm 1.
    Z err=transform(a,0,true);
    auto wx=weights(nx,dx),wy=weights(ny,dy);
    W denom=W(wx[0])*wy[0];
    for(int x=0;x<nx;++x) for(int y=0;y<ny;++y) {
        W num=W(wx[x])*wy[y];
        assert(0<=num && num<=denom);
        auto &z=a[index(x,y)];
        z={narrow(W(z.x)*num/denom),narrow(W(z.y)*num/denom)};
    }
    return old_error+transform(a,err+2,false);
}

Pair disk_choice(Pair z) {
    constexpr Z scale=1<<20;
    long double norm=std::hypot((long double)z.x,(long double)z.y);
    Z x=norm==0?0:Z(scale*(long double)z.x/norm);
    Z y=norm==0?0:Z(scale*(long double)z.y/norm);
    assert(x*x+y*y<=scale*scale);
    return {x,y};
}

int main() {
    int seed;
    if (!(std::cin>>seed>>dx>>dy)) return 1;
    assert((seed==5 && dx==114 && dy==199)||((seed==6 || seed==3) && dx==56 && dy==99));
    Z z_num,b_num,c_num,d_num;
    if (!(std::cin>>z_num>>b_num>>c_num>>d_num)) return 1;
    for (Z threshold:{z_num,b_num,c_num,d_num})
        assert(0<threshold && threshold<1000000);
    for(auto &r:roots) {
        if (!(std::cin>>r.x>>r.y)) return 1;
        assert(std::abs(r.x)<=unit+2 && std::abs(r.y)<=unit+2);
    }
    Grid theta(nx*ny),u(nx*ny),v(nx*ny);
    for(int k=-dx;k<=dx;++k) for(int l=-dy;l<=dy;++l) {
        Z re,im;
        if (!(std::cin>>re>>im)) return 1;
        assert(std::abs(re)<=(Z(1)<<41) && std::abs(im)<=(Z(1)<<41));
        re*=1<<13; im*=1<<13;
        int i=index((k+nx)%nx,(l+ny)%ny);
        if(!k && !l) {
            assert(re==0 && im==0);
            theta[i]={seed*unit/10,0};
            continue;
        }
        theta[i]={re,im};
        Z x=26*k,y=15*l,p=x*x-y*y,q=2*x*y,d=x*x+y*y;
        u[i]={narrow((W(re)*p-W(im)*q)/d),narrow((W(re)*q+W(im)*p)/d)};
        Z P=p*p-q*q,Q=2*p*q,D=d*d;
        v[i]={narrow((W(re)*P-W(im)*Q)/D),narrow((W(re)*Q+W(im)*P)/D)};
    }
    Grid extra(nx*ny);
    Z e0=transform(theta,1,false),e1=transform(u,2,false),e2=transform(v,2,false);
    for(int i=0;i<nx*ny;++i) {
        assert(std::abs(theta[i].y)<=e0);
        theta[i].y=0;
        Z r=unit-theta[i].x, a=u[i].x,b=u[i].y;
        assert(theta[i].x>e0 && r>e0+e1 && r<unit);
        assert(W(r-e0-e1)*(r-e0-e1)>W(a)*a+W(b)*b);
        Z h=narrow(W(v[i].x)+(W(a)*a-W(b)*b)/r);
        Z j=narrow(W(v[i].y)+2*W(a)*b/r);
        Z mass=narrow(W(r)-(W(a)*a+W(b)*b)/r);
        // Only this choice of disk direction uses a floating point proposal.
        // The integer test is the entire condition on a proposed direction.
        constexpr Z direction_scale=1<<20;
        Pair dir=disk_choice({h,j});
        v[i]={narrow(W(h)+W(mass)*dir.x/direction_scale),
              narrow(W(j)+W(mass)*dir.y/direction_scale)};
        auto d=disk_choice(v[i]);
        extra[i]={d.x*(unit/direction_scale),d.y*(unit/direction_scale)};
    }
    // On |u|<=r both quadratic-over-linear expressions have differential
    // bounded by 2|du|+|dr|. These nodal bounds survive positive smoothing.
    Z e_theta=smooth(theta,e0);
    // V also contains the linear term r*s, which costs one more radius for r.
    Z e_v=smooth(v,e2+4*e1+3*e0+6);
    Z e_s=smooth(extra,0);
    ExactSum sum=0,cross=0,dir_mass=0,whole=0;
    for(int i=0;i<nx*ny;++i) {
        auto z=v[i], s=extra[i];
        assert(std::abs(z.x)+std::abs(z.y)<=3*unit);
        assert(std::abs(s.x)+std::abs(s.y)<=2*unit);
        ExactSum mag=ExactSum(z.x)*z.x+ExactSum(z.y)*z.y;
        sum+=theta[i].x*mag;
        cross+=theta[i].x*(ExactSum(z.x)*s.x+ExactSum(z.y)*s.y);
        dir_mass+=theta[i].x*(ExactSum(s.x)*s.x+ExactSum(s.y)*s.y);
        whole+=mag*unit;
    }
    assert(e_v<unit);
    ExactSum scale=ExactSum(unit)*unit*unit*(nx*ny);
    ExactSum loss_scale=ExactSum(unit)*unit*(nx*ny);
    Z loss=9*e_theta+7*e_v;
    Z loss_cross=6*e_theta+e_v+3*e_s;
    Z loss_dir=4*e_theta+3*e_s;
    assert(100000000*(sum-loss_scale*loss)>z_num*seed*(10-seed)*scale);
    assert(10000000*(cross-loss_scale*loss_cross)>b_num*seed*scale);
    assert(10000000*(dir_mass-loss_scale*loss_dir)>c_num*seed*scale);
    assert(1000000*(whole-loss_scale*7*e_v)>d_num*scale);
    std::cout<<"All four integer comparisons passed at core fraction "<<seed<<"/10.\n";
}
