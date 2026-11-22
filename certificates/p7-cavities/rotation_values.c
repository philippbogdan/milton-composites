/* Value the two comparison functions at real points in rotated coordinates.
 * Uniform rounding and coefficient-truncation errors are bounded by the Python
 * checker. All sums here are sequential IEEE binary64 with contraction disabled. */
#include <math.h>
#include <stddef.h>
#include <stdint.h>

static void basis(double x, double *v, int n) {
    v[0] = 1.0;
    v[1] = 2.0*x - 1.0;
    for (int i=2; i<n; i++) v[i] = 2.0*v[1]*v[i-1]-v[i-2];
}

void values(size_t count, const double *x, const double *u, const double *z,
            int mode, const double *gcoeff, size_t np, const int32_t *index,
            const double *pcoeff, double *val, double *gap) {
    const int upper = mode & 1, sharp = mode & 2;
    const double eta = sharp ? 7.4e-8 : 4.0e-7;
    const double eps = sharp ? 21.0/1073741824.0 : 5.33e-8;
    const double center = sharp ? 0.118 : 0.05;
    const double delta = upper ? -eta : eta;
    const double den = upper ? 1.0+eps : 1.0-eps;
    const double scale = (1.0+delta)*(1.0+delta)/den;
    const double invsqrt2 = 0x1.6a09e667f3bcdp-1;
    for (size_t t=0; t<count; t++) {
        double X=fabs((x[t]+u[t])*invsqrt2), Y=fabs((x[t]-u[t])*invsqrt2), Z=fabs(z[t]);
        if (X<Y) {double t=X; X=Y; Y=t;}
        if (X<Z) {double t=X; X=Z; Z=t;}
        double xp=X+center*delta, v=Y/xp, w=Z/xp;
        double bv[22], bw[22], bt[18];
        basis(v*v,bv,22); basis(w*w,bw,22);
        double g=0;
        for (int i=0; i<18; i++) {
            double row=0;
            for (int j=0; j<18; j++) row+=gcoeff[18*i+j]*bw[j];
            g+=row*bv[i];
        }
        gap[t]=xp/(1.0+delta)-g;
        if (gap[t]<=0) {val[t]=0; continue;}
        double h=gap[t]/(0.5-g);
        basis(h,bt,18);
        double f=0;
        for (size_t j=0;j<np;j++) {
            f+=pcoeff[j]*bt[index[3*j]]*bv[index[3*j+1]]*bw[index[3*j+2]];
        }
        val[t]=scale*h*h*f;
    }
}
