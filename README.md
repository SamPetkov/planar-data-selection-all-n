# Planar data selection for every sample size

Samuil Petkov · Department of Physics, École normale supérieure, Université PSL

[Hexagon 2611.00511v1](https://hexagonmath.org/2611.00511v1) · [PDF](https://hexagonmath.org/pdf/2611.00511v1) · [LaTeX source](paper/main.tex)

How much accuracy do we lose when a mean must be the average of $n$ points drawn from the data, with repetitions allowed? For a finite planar multiset with positive variance, the worst ratio of constrained to unconstrained mean squared loss is

$$F(2,n) = \frac{2n}{2n-1}, \qquad n\ge 2.$$

The loss ratio is $4/3$ at $n=2$ and $6/5$ at $n=3$. The [earlier companion](https://github.com/SamPetkov/f23-planar-data-selection) treats the three-point selection problem.

## The triangle construction

The proof first preserves the mean while reducing the support to at most three points and keeping the variance from increasing. Given their weights $p$, choose three nonnegative integers $k_i$ summing to $n-1$ with $(n-1)k_i\le n^2p_i$. Each candidate selection adds one last point to these counts. Give candidate $i$ probability

$$\beta_i = \frac{n^2p_i-(n-1)k_i}{2n-1}.$$

The second-moment identity in the paper bounds the average error across the three candidates. At least one realizes the promised bound. Equality is possible even on a line. Take $2n-1$ copies of the origin and one copy of a unit point.

## Reproduce the finite checks

Use Python 3.10 or later with its standard library.

~~~sh
python -B check_triangle.py
~~~

[The checker](check_triangle.py) constructs a legal triangle for every ordered triple of nonnegative weights with common denominator 1 through 13 and each $n$ from 2 through 16. It checks all six independent entries of the matrix identity by clearing denominators, rejects any selection of a zero-weight label with positive probability, and enumerates the losses for the equality examples. The run covers 8,385 certificates, counting representations with different denominators separately.

The universal result, including support reduction and positivity of the remainder matrix, rests on the written proof. This companion has no Lean formalization.

## Source and attribution

The [paper directory](paper/) reproduces the published Hexagon source unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite Samuil Petkov and the version linked above. Files outside that directory are separate companion materials and carry no additional license grant.
