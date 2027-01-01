/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramPoint
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenKernelMassPointwise
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenKernelMassVolume
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMass

/-! # The kernel-mass child of the general-dimension Gram point bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_almost_eucl_slice_loc` (b).
Proof of the frozen `SplitFiberGramPointKernelMassGen E n` (`Prop173FloorSelectionGenGramPoint`):
for `z ∈ B_t(x, .9h)` the ball `B = B_t(z, ρh)` lies in `B_t(x, 37h/40)`; there the conjugate
kernel is at least `c₁(n, θ) h⁻ⁿ` (`prop173GenKernelPointwiseLower`), and
`vol_{t'} B ≥ c₀(n) vol_t B ≥ c₀(n) c₂(n, Y, ρ) hⁿ` (`prop173GenVolumeDistortion`,
`prop173GenNoncollapse`), so `ν_{x,t;t'}(B) ≥ c₁ c₀ c₂`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The conjugate kernel mass of balls in `B_t(x, .9h)`, general dimension.** Bamler III,
`Lem_almost_eucl_slice_loc` (b): `ν_{x,t;t'}(B_t(z, ρh)) ≥ c(Y, ρ, θ)` for
`z ∈ B_t(x, .9h)` and `t' ∈ [t - θh², t - θh²/2]`. -/
theorem splitFiberGramPointKernelMassGen_holds (n : ℕ) :
    SplitFiberGramPointKernelMassGen.{u} E n := by
  intro hE hn Y ρ θ hρ hθ
  subst hE
  have hdim : 0 < Module.finrank ℝ E := by omega
  set c₁ := prop173GenKernelPointwiseConstant (Module.finrank ℝ E) θ with hc₁def
  set c₀ := prop173GenVolumeDistortionConstant (Module.finrank ℝ E) with hc₀def
  set c₂ := prop173GenNoncollapseConstant (Module.finrank ℝ E) Y ρ with hc₂def
  have hc₁ : 0 < c₁ := prop173GenKernelPointwiseConstant_pos _ hθ.1
  have hc₀ : 0 < c₀ := Real.exp_pos _
  have hc₂ : 0 < c₂ := prop173GenNoncollapseConstant_pos _ Y hρ.1 hdim
  refine ⟨c₁ * (c₀ * c₂), 1 / 2, by positivity, by norm_num, ?_⟩
  intro η hη X hX hreg t ht x h hh hks hcurv hent z hz t' ht'
  have hs0 : 0 < h := hh.1
  have hηpos : 0 < η := hη.1
  have hcurv' : ENNReal.ofReal h ≤ curvatureRadius X.data.S x t :=
    ENNReal.ofReal_le_of_le_toReal hcurv
  have hks' : X.kernelStart ≤ t - h ^ 2 := by
    have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hηpos).2 (by linarith only [hη.2])
    have hmul : h ^ 2 ≤ η⁻¹ * h ^ 2 := le_mul_of_one_le_left (sq_nonneg h) hi
    simp only [splittingStart] at hks
    linarith only [hks, hmul]
  let g := X.data.S.base.metric
  let B := {w | riemannianEDistOf (g t) z w < ENNReal.ofReal (ρ * h)}
  have hBsub : B ⊆ {y | riemannianEDistOf (g t) x y < ENNReal.ofReal (37 * h / 40)} := by
    intro y hy
    have hρs : 0 ≤ ρ * h := mul_nonneg hρ.1.le hs0.le
    calc riemannianEDistOf (g t) x y
        ≤ riemannianEDistOf (g t) x z + riemannianEDistOf (g t) z y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (9 * h / 10) + ENNReal.ofReal (ρ * h) := ENNReal.add_lt_add hz hy
      _ = ENNReal.ofReal (9 * h / 10 + ρ * h) := (ENNReal.ofReal_add (by positivity) hρs).symm
      _ ≤ ENNReal.ofReal (37 * h / 40) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith only [hρ.2, hs0]
  have hBm : MeasurableSet B := X.measurableSet_edist_ball t z (ρ * h)
  have hhs : 0 < θ * h ^ 2 := by have := hθ.1; positivity
  have ht't : t' < t := by linarith only [ht'.2, hhs]
  have ht'D : t' ∈ Icc (t - h ^ 2 / 2) t := by
    refine ⟨?_, ht't.le⟩
    have hle : θ * h ^ 2 ≤ h ^ 2 / 2 := by nlinarith only [hθ.2, sq_nonneg h]
    linarith only [ht'.1, hle]
  have hvt : ENNReal.ofReal (c₂ * h ^ Module.finrank ℝ E) ≤ sliceVolume g t B :=
    prop173GenNoncollapse hdim X hX hreg Y hρ x ht ⟨hηpos, hη.2⟩ hs0 hks hcurv' hent z hz
  have hvol : ENNReal.ofReal c₀ * ENNReal.ofReal (c₂ * h ^ Module.finrank ℝ E) ≤
      sliceVolume g t' B := by
    refine le_trans ?_ (prop173GenVolumeDistortion X hreg x ht hs0 hks' hcurv' B hBm
      hBsub ht'D)
    gcongr
  have hsn : 0 < h ^ Module.finrank ℝ E := by positivity
  rw [conjugateKernelMeasure_of_lt _ _ ht't]
  calc ENNReal.ofReal (c₁ * (c₀ * c₂))
      = ENNReal.ofReal (c₁ / h ^ Module.finrank ℝ E) *
          (ENNReal.ofReal c₀ * ENNReal.ofReal (c₂ * h ^ Module.finrank ℝ E)) := by
        rw [← ENNReal.ofReal_mul hc₀.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (c₁ / h ^ Module.finrank ℝ E) * sliceVolume g t' B := by gcongr
    _ = ∫⁻ _ in B, ENNReal.ofReal (c₁ / h ^ Module.finrank ℝ E) ∂sliceVolume g t' :=
        (setLIntegral_const B _).symm
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (X.kernel x t y t') ∂sliceVolume g t' :=
        setLIntegral_mono' hBm fun y hy => ENNReal.ofReal_le_ofReal
          (prop173GenKernelPointwiseLower hdim X hX hreg hθ x ht hs0 hks' hcurv' y
            (hBsub hy) ht')
    _ = (sliceVolume g t').withDensity (fun y => ENNReal.ofReal (X.kernel x t y t')) B :=
        (withDensity_apply _ hBm).symm

end RicciFlow.Bamler.Structure
