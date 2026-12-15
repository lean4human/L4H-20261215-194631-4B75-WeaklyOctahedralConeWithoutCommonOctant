# A weakly octahedral cone of lines with no common octant

## Original statement

For every nonzero $x\in\mathbb R^3$, let $S_x$ be the set of lines through the origin having some nonzero spanning vector at angle strictly less than $\pi/4$ to $x$. Then $S_x$ is weakly octahedral and is not octahedral.

## Source or original work

Jonathan A. Noel presents the example in Open Problem Garden. In the corresponding MathOverflow note he describes it as a proposed example.

## Definitions and assumptions

Every three-element subset must meet a pair of opposite closed faces of a regular octahedron centered at the origin. The octahedron may vary with the triple. The second assertion excludes any one such pair working for the entire set. The axis must be nonzero so its angle is defined.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Partitioning the Projective Plane

https://web.archive.org/web/20260608135427id_/https://www.openproblemgarden.org/op/partitioning_the_projective_plane

File SHA-256: 73ebb0de5305c6f672a0e40a5e08103cf91cc999e0bbd7031bda3eb6d54cdbf2

Open Problem Garden, node 56328, Discussion, example after the Lemma

The fact that $ S_1,S_2,S_3 $ and $ S_4 $ partition the projective plane seems to be important. Here is an example of a weakly octahedral set that is not octahedral: Fix any vector $ x $ and let $ S $ be the set of all lines which are spanned by vectors which meet $ x $ at an angle strictly less than $ \frac{\pi}{4} $.
