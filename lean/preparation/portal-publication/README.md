# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classifying numerical semigroups in which adjacent elements force a tail

## Original statement

    Classify the numerical semigroups that avoid the pattern $++-$. This means that for every $n\in\mathbb N$,
    $$
    (n\in S\ \text{and}\ n+1\in S)\ \Longrightarrow\ n+2\in S.
    $$
    
    Give an explicit classification by residue classes. For a positive integer $m$ and a vector $a=(a_0,\ldots,a_{m-1})$ of nonnegative integers, put $b_t=a_{t\bmod m}$ for each $t\in\mathbb N$. For $0\le r<m$ define
    $$
    W_r=m a_r+r,\qquad
    E_r=m\max\left\{a_r,\ b_{r+1}\mathbin{\dot{-}}\left\lfloor\frac{r+1}{m}\right\rfloor\right\}+r,
    $$
    where $u\mathbin{\dot{-}}v=\max\{u-v,0\}$ is subtraction truncated at zero.
    
    Prove that a subset $S\subseteq\mathbb N$ is a numerical semigroup avoiding $++-$ if and only if there is a unique pair $(m,a)$ satisfying all of the following conditions.
    
    - $a_0=0$, and $a_r>0$ for every $0<r<m$.
    - For every $0\le r,s<m$, $b_{r+s}\le a_r+a_s+\left\lfloor\frac{r+s}{m}\right\rfloor$.
    - For every $0\le r,s<m$, $W_s+1\le m+E_r$.
    - For every $n\in\mathbb N$, $n\in S$ if and only if $b_n\le\left\lfloor\frac{n}{m}\right\rfloor$.

## Source or original work

    Arsh Chhabra and Stephan Ramon Garcia posed this question in the first version of Numerical semigroups from rational matrices, Part Three, in Section Eight, Problem Eight dot Three, on page fourteen.

## Definitions and assumptions

    Take $\mathbb N=\{0,1,2,\ldots\}$. A numerical semigroup is a subset of $\mathbb N$ that contains $0$, is closed under addition, and has finite complement in $\mathbb N$. The domain includes $S=\mathbb N$.
