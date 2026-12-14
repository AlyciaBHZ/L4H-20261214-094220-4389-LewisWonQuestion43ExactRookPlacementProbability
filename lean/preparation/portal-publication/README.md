# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact probability of a complete rook placement on a random square crossword grid (Lewis–Won Question 4.3, first part)

## Original statement

    Fix $n\ge 1$ and choose an $n\times n$ grid uniformly. Use the following row recurrence to evaluate the probability that it admits a complete rook placement. A row mask is a subset of $[n] = \{1,\ldots,n\}$. For a mask $W$, let $\mathcal R(W)$ consist of the subsets of $W$ that meet each maximal interval of $W$ exactly once.
    
    The table $D_0$ has a single entry of weight $1$ at $(\varnothing,\{\varnothing\})$. For every entry $(U,\mathcal F)$ of $D_k$ and every next row mask $W\subseteq[n]$, form
    $$
    \mathcal F'=\{(S\cap W)\cup R : S\in\mathcal F,\ U\setminus W\subseteq S,\ R\in\mathcal R(W),\ R\cap S=\varnothing\}.
    $$
    If $\mathcal F'\ne\varnothing$, add $D_k(U,\mathcal F)$ to the entry $(W,\mathcal F')$ of $D_{k+1}$. All entries of $D_{k+1}$ start at zero. Then the exact probability is
    $$
    \Pr(\text{at least one complete rook placement})
     = 2^{-n^2}\sum_{(U,\mathcal F):\,U\in\mathcal F}D_n(U,\mathcal F).
    $$

## Source or original work

    Joel Brewster Lewis and Robert Won, Non-attacking rook placements on crossword grids, arXiv:2609.03081v1 (2 September 2026), DOI 10.48550/arXiv.2609.03081. Section 4.3, Question 4.3, first part, printed and PDF page 22. Grid and placement definitions on page 3.

## Definitions and assumptions

    All $2^{n^2}$ black-and-white colorings are equally likely, including the all-black grid. A complete rook placement is a subset of the white cells containing exactly one cell in each maximal contiguous horizontal or vertical white run. Runs of length one are allowed, and the all-black grid has the empty placement.
