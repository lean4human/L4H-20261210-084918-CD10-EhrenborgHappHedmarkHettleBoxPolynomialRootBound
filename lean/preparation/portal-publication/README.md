# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ehrenborg–Happ–Hedmark–Hettle Conjecture 9.7 on box-polynomial root bounds

## Original statement

    For nonnegative integers $m,n$, define the box polynomial (Definition 2.1) by
    $$
    B_{m,n}(x)=\sum_{n\ge\lambda_1\ge\cdots\ge\lambda_m\ge 0}\prod_{j=1}^m(x+\lambda_j),
    $$
    where the sum ranges over all weakly decreasing lists of $m$ integers from $0$ through $n$. The empty list contributes $1$.
    
    Conjecture 9.7 asks for a bound of order $O(m\sqrt n)$ on the imaginary parts of its complex roots. Does there exist a real constant $C>0$ such that for every pair of positive integers $m,n$ and every $z\in\mathbb C$ with $B_{m,n}(z)=0$, one has
    $$
    |\operatorname{Im}z|\le C m\sqrt n?
    $$

## Source or original work

    Richard Ehrenborg, Alex Happ, Dustin Hedmark, and Cyrus Hettle, Box polynomials and the excedance matrix, arXiv:1708.09804v1 (31 August 2017). §9, Conjecture 9.7, printed and PDF p. 22. Definition 2.1, p. 2, defines the box polynomial.

## Definitions and assumptions

    The same $C$ is required for all positive $m,n$ and all complex roots. Definition 2.1 also covers zero indices. Since $B_{0,n}=1$ and $B_{m,0}=x^m$, those cases satisfy the bound automatically.
