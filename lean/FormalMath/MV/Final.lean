/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@487d55985d80f85f6b749248c513ec43eae38336 (`zeta23/Zeta23/MV/Final.lean`).
Local modifications: relocated under `FormalMath.MV`; updated internal imports; added concrete non-vacuity `example` witness.
-/

import FormalMath.MV.Eigen
import FormalMath.MV.Duality

/-!
# The Montgomery–Vaughan weighted Hilbert inequality

`eigen_bound` (`Zeta23/MV/Eigen.lean`) is exactly `EigenBound 13`; the spectral reduction of
`Duality.lean` turns it into `MVDiag 13` and, via polarization (`Zeta23/MV.lean`), into the
bilinear `∃ C > 0, MVHilbert C` of `Hypotheses.lean` (C = 26) — discharging `PaperInputs.MV`.
-/

noncomputable section

namespace Zeta23
namespace MV

theorem eigenBound_thirteen : EigenBound 13 :=
  fun _ι _ _ _freq _δ h u hu μ heig => eigen_bound h u hu μ heig

/-- **`MVDiag 13`** — the weighted Hilbert inequality, literature (diagonal) form. -/
theorem mvDiag_thirteen : MVDiag 13 := mvDiag_of_eigenBound eigenBound_thirteen

/-- **H-MV:** `∃ C > 0, MVHilbert C` (the field `PaperInputs.MV`). -/
theorem mv_hilbert : ∃ C : ℝ, 0 < C ∧ MVHilbert C :=
  mvHilbert_of_eigenBound (by norm_num) eigenBound_thirteen

end MV
end Zeta23

end

/-- Concrete non-vacuity witness: unconditional `MVDiag 13` and `∃ C > 0, MVHilbert C`. -/
example : Zeta23.MVDiag 13 ∧ ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C :=
  ⟨Zeta23.MV.mvDiag_thirteen, Zeta23.MV.mv_hilbert⟩
