import Lax641446.GapReduction

/-!
---
title: Constant-factor hardness of uniform sparsest cut
type: theorem
---
For every fixed real $C>1$, a deterministic polynomial-time reduction maps a 3-CNF formula to a rational-capacity graph with unit demands and a positive rational threshold $a$. Satisfiable formulas give optimum at most $a$. Unsatisfiable formulas give optimum strictly greater than $Ca$.
-/

namespace Lax641446.UniformHardness
open Lax641446.GapReduction

axiom hardness (C : ℝ) (hC : 1 < C) : HasGapReduction C

end Lax641446.UniformHardness
