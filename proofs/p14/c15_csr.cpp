// Sparse matrix-vector products for proposing nodal potentials.
// The continuum test accepts arbitrary rounded potentials.
#include <cstdint>
extern "C" void c15_matvec(int n, const std::int32_t* rows, const std::int32_t* cols,
                          const double* weights, const double* x, double* y) {
    for (int i=0; i<n; ++i) {
        double sum=0.0;
        for (int j=rows[i]; j<rows[i+1]; ++j) sum+=weights[j]*x[cols[j]];
        y[i]=sum;
    }
}
