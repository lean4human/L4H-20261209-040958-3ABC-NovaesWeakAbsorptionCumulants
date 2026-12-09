# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Novaes’s finite-channel weak-absorption cumulant conjecture for Wigner time delay

## Original statement

    Consider a perfectly coupled chaotic cavity with uniform absorption, broken time-reversal symmetry ($\beta=2$), and a finite number $M$ of open channels. In dwell-time units, $\gamma=\tau_d/\tau_a$ and $Q(\gamma)=(I_M-SS^\dagger)/\gamma$ for $\gamma>0$. The Wigner time delay is $\tau_W=M^{-1}\operatorname{Tr}Q$.
    
    Use Grabsch’s finite-channel joint law. On $[0,\infty)^M\times[0,1]^M$, with $\Delta(z)=\prod_{i<j}(z_i-z_j)$, the inverse proper delays are $\gamma+x_i$ and the joint density is proportional to $W_\gamma$.
    
    $$
    W_\gamma(x,u)=e^{-M(\sum_i x_i+\gamma\sum_j u_j)}
    \Delta(x)^2\Delta(u)^2\prod_{i,j=1}^M\bigl(x_i+\gamma(1-u_j)\bigr),
    \qquad
    \tau_W(\gamma,x)=\frac1M\sum_{i=1}^M\frac{1}{\gamma+x_i}.
    $$
    
    At $\gamma=0$, the same weight gives the no-absorption law, with $x$-marginal proportional to $e^{-M\sum_i x_i}\Delta(x)^2\prod_i x_i^M$. Let $m_r(\gamma)=\mathbb E_\gamma[\tau_W^r]$ with $m_0=1$. The cumulant $k_r(\gamma)$ is $r!$ times the coefficient of $t^r$ in the formal logarithm of $\sum_{j=0}^r m_j(\gamma)t^j/j!$. In particular, $k_1$ is the mean and $k_2$ is the variance.
    
    Does Eq. (41) hold for every pair of positive integers $M,n$ with $n<M$?
    
    $$
    k_n(\gamma)=k_n(0)-\frac{M^2}{2}\,k_{n+1}(0)\,\gamma+O(\gamma^2),
    \qquad \gamma\downarrow0.
    $$
    
    For each fixed $(M,n)$ the remainder means that there exist $C\geq0$ and $\delta>0$ such that the absolute difference from the displayed constant and linear terms is at most $C\gamma^2$ for all $0<\gamma<\delta$.

## Source or original work

    Marcel Novaes, Time delay statistics for chaotic cavities with absorption, arXiv:2305.18235v1 (25 May 2023). arXiv:2305.18235v1, §4, p. 6, Eq. (41) and the finite-M conjecture in the next sentence.

## Definitions and assumptions

    Use perfect coupling, uniform absorption, broken time-reversal symmetry ($\beta=2$), and dwell-time units. The integers satisfy $1\le n<M$, the range in which the moments through $n+1$ at zero absorption are finite. The limit varies only $\gamma>0$.
