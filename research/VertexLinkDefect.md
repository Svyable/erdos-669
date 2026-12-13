# Anchor-sensitive leave-graph attack on rich lines

Status: written unconditional finite theorem; new Lean candidate, not kernel-certified until its dedicated exact-head audit passes. No claim of resolving the asymptotic limit question or historical novelty.

For a finite set V of n real planar points and L the family of all lines containing at least k>=3 points, let B_i be the actual trace of line i on V. Fix a rich anchor line a of size h; put o=n-h. The leave graph contains precisely the unordered pairs not covered by any rich line. For every vertex x, the links B_i minus {x} of lines through x are disjoint. Therefore

  leave_degree(x) + sum_{i through x} (|B_i|-1) = n-1.

Summation yields the exact ordered-pair identity

  2 |leave edges| + sum_i |B_i| (|B_i|-1) = n(n-1).

In particular k |L| <= n floor((n-1)/(k-1)). More strongly, if x is outside the anchor, each rich line through x meeting the anchor contains exactly one anchor point, and spends at least k-2 distinct other external points. Thus x has at most floor((o-1)/(k-2)) covered anchor neighbors. Summing the missing cross-pairs, and paying the anchor's full internal cost separately, gives

  (|L|-1) k(k-1) + h(h-1) + 2o max(0,h-floor((o-1)/(k-2))) <= n(n-1)

when o>0 (Lean uses natural subtraction and also covers o=0). Unlike the global scalar pair count, this sees the cross-budget forced by a particular large line. It strengthens the usual anchor-cost bound whenever h>(o-1)/(k-2).

## Equality and barrier
The integer points (-4,0),(-5,0),(-8,0),(0,0),(1,0),(0,1),(4,2),(10,3) have exactly four 3-rich lines: the five-point anchor and the three triangle sides. Their directed leave mass is 18. Equality holds: 3*6+5*4+2*3*(5-2)=56=8*7. The Lean finite packing fixture checks the same incidence pattern; the independent Python test checks the real-plane realization.

Abstract linear packings alone cannot force any positive leave fraction: PG(2,3) has 13 vertices and 13 four-point blocks covering every pair. More generally projective spaces over F3 provide such pair-complete four-point designs in arbitrary dimensions (written observation). The finite PG(2,3) checker is not a real planar point configuration. The new exact cut is a structural tool for heavy-line regimes, not an all-configurations strict coefficient improvement.

## Next missing bridge
For the diffuse regime max trace=o(n), the anchor term may vanish. One needs a geometric hypothesis unavailable in arbitrary linear packings: e.g. signed orientation/order, real-line arrangement constraints, or a family of cuts whose uncovered pairs cannot be recycled. Melchior-type bounds are classical and should be credited if used. The goal is a stronger location-sensitive leave lower bound, not another equivalent pair count.

## Verification
Base 66cf186886cdd4b6310e96b69da3a0221281ebe3. Lean 4.33.1 / repository-pinned Mathlib. The new module imports Solution, not Challenge, and transports the theorem to its actual linesWithAtLeastPointsFor using the finite pair-generated line set. Twenty-one named transitive audits configured. No local Lean compiler was available. Independent exact Python: 1506 real integer-grid families, sharp eight-point fixture, projective-plane barrier; normal and -O both passed. Local checker SHA256 167345bf280803f503cec16b6dd3f89b9d973157fe4180fc2cb97c33ce37265d.
No merge or registry/upstream submission.

Reproduce:
  lake build Solution
  lake env lean research/VertexLinkDefect.lean
  python3 research/vertex_link_check.py
  python3 -O research/vertex_link_check.py
