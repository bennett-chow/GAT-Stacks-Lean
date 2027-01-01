/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CompactOrientableSphericalSurface

/-! # The actual orientable spherical-link contradiction in Bamler III

This is the last geometric contradiction in the proof reducing
`Prop_reg_codim_4` to `Prop_eps_reg_codim_4_weaker`,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 6038–6043.
The link, its orientation, compactness, nonemptiness, unit curvature and exact
normalized entropy/area identity remain explicit. Their construction from the
one-coordinate static counterexamples is a separate unresolved producer.
The geometric supplier's Synge step agrees with Chow et al., *The Ricci Flow:
Techniques and Applications, Part I*, GSM 77, `tex/chapters/chapter1.tex`,
theorem `hey op synges thm` and its proof: closedness, even dimension and
orientability are all required.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal

universe u
namespace RicciFlow.Bamler.Structure

/-- An actual closed nonempty orientable unit-curvature surface cannot have
area equal to `exp W` times the unit two-sphere area for a negative entropy W.
No connectedness assumption on the link is required. -/
theorem not_negative_entropy_area_of_orientable_unit_link
    (N : ClosedOrientedManifold.{u} 2)
    (g : SmoothRiemannianMetric (𝓡 2) N.Carrier)
    (hne : Nonempty N.Carrier) (hcurv : RicciFlow.Geometry.UnitSurfaceCurvature N g)
    {W : ℝ} (hW : W < 0)
    (harea : riemannianVolumeMeasure (𝓡 2) N.Carrier g Set.univ =
      ENNReal.ofReal (Real.exp W * (4 * Real.pi))) : False := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hlower :=
    RicciFlow.Geometry.four_pi_le_riemannianVolume_of_nonempty_orientable_unit_surface
      N g hcurv hne
  have hpositive : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hstrict : Real.exp W * (4 * Real.pi) < 4 * Real.pi :=
    mul_lt_of_lt_one_left hpositive (Real.exp_lt_one_iff.mpr hW)
  have hstrict' : ENNReal.ofReal (Real.exp W * (4 * Real.pi)) <
      ENNReal.ofReal (4 * Real.pi) :=
    (ENNReal.ofReal_lt_ofReal_iff hpositive).mpr hstrict
  rw [harea] at hlower
  exact not_lt_of_ge hlower hstrict'

end RicciFlow.Bamler.Structure
