# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The BKM spherical potential in ambient coordinates

## Original statement

    Find the potential term $V(X)$ of the spherical Hamiltonian $\widetilde I_0=\tfrac12\|Y\|^2+V(X)$ in ambient Cartesian coordinates. Here $Y$ is the tangent vector dual to the cotangent momentum under the standard sphere metric. In (32) the potential is the coefficient of $t^{N-1}$ in the polynomial of degree at most $N-1$ interpolating the values $\widetilde U(q_i)$, so
    $$
    V(X)=\sum_{i=1}^N\frac{\widetilde U(q_i)}{\prod_{1\le j\le N,\ j\ne i}(q_i-q_j)}.
    $$
    Show that $\det M\ne 0$ and that the ambient formula is
    $$
    V(X)=\frac{\det M[N-1\leftarrow b]}{\det M}.
    $$

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1 (2026). Section 5.2, PDF pages 37–38, Problem 32, first sentence on page 38.

## Definitions and assumptions

    Let $N,n\ge 1$ be integers. In the $N$-gap reduction of an $n$-component BKM system, take real polynomials $c,m$ with $c$ monic of degree $2N+n$, $m\ne 0$, and $\deg m\le n$. For type IV, $\deg m<n$ and $[t^{2N+n-1}]c=0$. The original Stäckel system (32) has kinetic factor $f\equiv 1$ and separated potential $U(t)=c(t)/m(t)$.
    
    Choose real numbers $a_0<\cdots<a_N$ and set $F(t)=-4\prod_{\alpha=0}^N(t-a_\alpha)$, the new kinetic factor. Write the two level polynomials in (33) as $H(t)=\sum_{j=0}^{N-1}h_jt^{N-1-j}$ and $\widetilde H(t)=\sum_{j=0}^{N-1}\widetilde h_jt^{N-1-j}$. Keep both polynomials as parameters of the construction. With $D=mF$ and $B=c-mH+D\widetilde H$, equation (33) gives $\widetilde U(t)=B(t)/D(t)$ wherever $D(t)\ne 0$.
    
    Work on the regular spherical coordinate chart $a_{i-1}<q_i<a_i$ for $1\le i\le N$, with $m(q_i)\ne 0$ for all $i$. For a point $X=(X_0,\ldots,X_N)$ on the unit sphere, the coordinate identity in the paper gives
    $$
    P_X(t)=\sum_{\alpha=0}^{N}X_\alpha^2\prod_{\beta\ne\alpha}(t-a_\beta)=\prod_{i=1}^N(t-q_i).
    $$
    In all ambient products the indices run from $0$ to $N$ unless otherwise specified.
    
    For a polynomial $A$, let $\operatorname{rem}_{P_X}A$ denote the remainder of $A$ on division by the monic polynomial $P_X$. Define the matrix $M$ and column $b$ by
    $$
    M_{ij}=[t^i]\operatorname{rem}_{P_X}(Dt^j),\qquad b_i=[t^i]\operatorname{rem}_{P_X}B,\qquad 0\le i,j<N.
    $$
    Let $M[k\leftarrow b]$ denote $M$ with its column of index $k$ replaced by $b$. The entries of $M$ and $b$ use only the ambient coordinates and the fixed parameters.
