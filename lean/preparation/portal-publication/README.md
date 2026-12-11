# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The factor of two for parity-separated partitions in the Ballantine–Welch convention

## Original statement

    For every positive integer $n$, use the Ballantine–Welch convention to define the following counts.
    
    - $p_{ou}^{ed}(n)$ counts the partitions of $n$ in which every odd part is smaller than every even part.
    - $p_{ed}^{ou}(n)$ counts the partitions of $n$ in which every even part is smaller than every odd part.
    
    Prove that
    $$
    p_{ou}^{ed}(n) > 2p_{ed}^{ou}(n)
    $$
    for $n=23$ and for every integer $n\ge 25$.

## Source or original work

    Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, Manjil P. Saikia, Inequalities and Parity Biases involving Partitions with Parts Separated by Parity, arXiv preprint 2611.38934v1, 28 November 2026. The second clause of Conjecture 10.3 on page 19, referring to inequality (1.16) on page 5. The families are defined on page 1 and Convention (BW) on page 2.

## Definitions and assumptions

    A partition of $n$ is an unordered collection of positive integer parts with total $n$, with multiplicities. In both counts the even parts are pairwise distinct and the odd parts may repeat. The part $1$ is allowed. Either parity may be absent. A partition into odd parts alone or into distinct even parts alone is included in both counts.
