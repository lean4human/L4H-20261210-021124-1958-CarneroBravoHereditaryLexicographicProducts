# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hereditary homotopy types for lexicographic graph products (Carnero Bravo, Question 22)

## Original statement

    Let $G$ and $H$ be finite simple graphs, each with at least two vertices and each in $\mathcal{SW}$. Is the lexicographic product $G\circ H$ in $\mathcal{W}$?
    
    Equivalently, for every $T\subseteq V(G)\times V(H)$, does the geometric realization of $I((G\circ H)[T])$ have property $\mathcal{P}$?

## Source or original work

    Andrés Carnero Bravo, On independence complexes of graph products, arXiv:2505.06457v2 (2025). §4, Question 22 and Theorem 21, printed and PDF p. 9. The graph product and hereditary classes are defined in §2, pp. 2–4.

## Definitions and assumptions

    For a simple graph $F$, the faces of its independence complex $I(F)$ are its independent vertex sets. Write $F[S]$ for the subgraph induced by $S\subseteq V(F)$. The vertices of $G\circ H$ are pairs $(g,h)$. Two pairs $(g,h)$ and $(g',h')$ are adjacent when $g$ and $g'$ are adjacent in $G$, or when $g=g'$ and $h$ and $h'$ are adjacent in $H$.
    
    A space has $\mathcal{SP}$ if it is contractible or homotopy equivalent to an ordinary wedge of spheres. It has $\mathcal{P}$ if it has $\mathcal{SP}$ or is homotopy equivalent to a disjoint union of such wedges. Spheres of dimension zero are allowed. A wedge identifies the chosen basepoints, and the empty wedge is a point. The empty disjoint union is the empty space.
    
    With the vertexless convention made explicit in Lean, $\mathcal{SW}$ requires $\mathcal{SP}$ for the realizations of the independence complexes of all nonempty induced subgraphs. The class $\mathcal{W}$ requires $\mathcal{P}$ for those of all induced subgraphs, including the vertexless subgraph, whose realization is empty.
