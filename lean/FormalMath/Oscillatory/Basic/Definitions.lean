/-
Copyright (c) 2026 Expdb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Expdb contributors
SPDX-License-Identifier: Apache-2.0
Ported from `teorth/expdb`@e5010ca118ad2402771327354fff9ffb4c1e4d74 (`Expdb/Basic/Definitions.lean`).
Local modifications: relocated under `FormalMath.Oscillatory`; converted Lean `v4.32.0` `module`/`public` syntax to non-module Lean `v4.36.0`; updated internal imports.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Basic definitions

This module contains the definitions mentioned in the blueprint's Basic notation chapter
(`notation-chapter`).

When a blueprint convention already has a standard Mathlib representation,
prefer using that representation directly, for example:
- the notation `e(θ)` is `𝐞 θ` after `open scoped FourierTransform`;
- for indicator functions, use `Set.indicator`;
- for suprema and infima, including those of empty sets, use Mathlib's `sSup` and `sInf`;
- for finite cardinalities use `Finset.card`.
-/

namespace Expdb

/-- A family in a pseudo-metric space is `δ`-separated when distinct indices have values at
least `δ` apart. This uses a non-strict inequality, unlike `Metric.IsSeparated`. -/
def IsSeparatedFamily {ι α : Type*} [PseudoMetricSpace α] (δ : ℝ) (x : ι → α) : Prop :=
  Pairwise fun i j => δ ≤ dist (x i) (x j)

/-- A finite set is `δ`-separated when distinct elements are at least `δ` apart. -/
def IsSeparated {α : Type*} [PseudoMetricSpace α] (δ : ℝ) (W : Finset α) : Prop :=
  IsSeparatedFamily δ fun t : W => (t : α)

/-- A finite set is `1`-separated. -/
abbrev IsOneSeparated {α : Type*} [PseudoMetricSpace α] (W : Finset α) : Prop :=
  IsSeparated 1 W

/-- A family in a normed type is `C`-bounded when every value has norm at most `C`. -/
def IsBoundedFamily {ι β : Type*} [Norm β] (C : ℝ) (a : ι → β) : Prop :=
  ∀ i, ‖a i‖ ≤ C

/-- A family in a normed type is `1`-bounded. -/
abbrev IsOneBounded {ι β : Type*} [Norm β] (a : ι → β) : Prop :=
  IsBoundedFamily 1 a


/-- Concrete non-vacuity witness: the constant `0` family on `Fin 2` is `1`-bounded. -/
example : IsOneBounded (fun _ : Fin 2 => (0 : ℝ)) := fun _ => by simp

end Expdb
