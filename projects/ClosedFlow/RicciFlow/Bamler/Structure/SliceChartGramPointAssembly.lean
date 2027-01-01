/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import RicciFlow.Bamler.Structure.SliceChartGramPoint
import RicciFlow.Bamler.Structure.SliceChartGramPointChildren

/-! # Assembly: pointwise Gram closeness from oscillation and kernel mass

Bamler III (arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc` (b), direct
route. If `|G_ij(x, t) - δ_ij| > ε`, the oscillation child keeps the Gram error
above `ε/2` on `B_t(x, ρ s) × [t - h s², t - h s²/2]`, a window inside the
splitting band. The kernel-mass child and `splittingGramError_lower_of_window`
bound the integrated Gram error below by `ε c h / 4 > η`, contradicting the
strong splitting bound.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The oscillation and kernel-mass children give the pointwise Gram bound. -/
theorem sliceChartGramPoint_of_children
    (hOsc : SliceChartGramPointOscillationStatement.{u, uE})
    (hMass : SliceChartGramPointKernelMassStatement.{u, uE}) :
    SliceChartGramPointStatement.{u, uE} := by
  intro A ε hε
  obtain ⟨C, h₁, η₁, hC, hh₁, hη₁, hO⟩ := hOsc A
  set ρ : ℝ := min (1 / 20) (ε / (4 * C)) with hρdef
  set h : ℝ := min (min (1 / 2) h₁) (ε / (4 * C)) with hhdef
  have hεC : 0 < ε / (4 * C) := by positivity
  have hρpos : 0 < ρ := lt_min (by norm_num) hεC
  have hhpos : 0 < h := lt_min (lt_min (by norm_num) hh₁) hεC
  have hρ : ρ ∈ Ioc (0 : ℝ) (1 / 20) := ⟨hρpos, min_le_left _ _⟩
  have hh : h ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hhpos, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨c, η₂, hc, hη₂, hM⟩ := hMass A ρ h hρ hh
  refine ⟨min (min η₁ η₂) (min (h / 2) (ε * c * h / 8)), by positivity, ?_⟩
  intro E _ _ _ hE X δ y hX hreg hy q t η s B ht hη hs hks hss hse hcurv hent hyh
  dsimp only
  intro x hx i j
  refine le_of_not_gt fun hne => ?_
  have hηpos : 0 < η := hη.1
  have hηη₁ : η ≤ η₁ := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηη₂ : η ≤ η₂ := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηh : η ≤ h / 2 := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η ≤ ε * c * h / 8 := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs2 : 0 < s ^ 2 := by have := hs.1; positivity
  -- The window `[t - h s², t - h s²/2]` lies in the splitting band.
  have hhinv : h ≤ η⁻¹ := by
    have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hηpos).2 (by linarith [hh.2])
    linarith [hh.2]
  have hwin : Icc (t - h * s ^ 2) (t - h * s ^ 2 / 2) ⊆
      Icc (splittingStart t η s) (splittingEnd t η s) := by
    intro t' ht'
    have ha : h * s ^ 2 ≤ η⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_right hhinv hs2.le
    have hb : η * s ^ 2 ≤ h / 2 * s ^ 2 := mul_le_mul_of_nonneg_right hηh hs2.le
    unfold splittingStart splittingEnd
    constructor <;> nlinarith [ht'.1, ht'.2]
  -- The ball about `x` is open.
  have hSopen : IsOpen {x' : X.data.M |
      riemannianEDistOf (X.data.S.base.metric t) x x' < ENNReal.ofReal (ρ * s)} :=
    isOpen_lt
      (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
        (X.data.S.base.metric t) x) continuous_const
  have aux : ∀ a a' d : ℝ, ε < |a - d| → |a' - a| ≤ ε / 2 → ε / 2 ≤ |a' - d| := by
    intro a a' d h1 h2
    have h3 := abs_sub_abs_le_abs_sub (a - d) (a' - d)
    rw [sub_sub_sub_cancel_right, abs_sub_comm a a'] at h3
    linarith
  have key := splittingGramError_lower_of_window X.data.S.base.metric X.kernel t η s q
    (splittingLinearAction B (poleShiftedCoordinates y t q)) i j
    (a := t - h * s ^ 2) (b := t - h * s ^ 2 / 2) (c := c) (e := ε / 2) _ hSopen
    (by positivity) hc.le hwin
    (fun t' ht' => hM E hE X hX hreg q t η s ht ⟨hηpos, hηη₂⟩ hs hks hcurv hent x hx t' ht')
    (fun t' ht' x' hx' => by
      have ht'' : t' ∈ Icc (t - h₁ * s ^ 2) t := by
        have hh1 : h ≤ h₁ := (min_le_left _ _).trans (min_le_right _ _)
        have := mul_le_mul_of_nonneg_right hh1 hs2.le
        constructor <;> nlinarith [ht'.1, ht'.2]
      have ho := hO E hE X δ y hX hreg hy q t η s B ht ⟨hηpos, hηη₁⟩ hs hks hss hse hcurv
        hent hyh x hx ρ hρ x' hx' t' ht'' i j
      have htt : (t - t') / s ^ 2 ≤ h := by
        rw [div_le_iff₀ hs2]; linarith [ht'.1]
      have hCb : C * (ρ + (t - t') / s ^ 2) ≤ ε / 2 := by
        calc C * (ρ + (t - t') / s ^ 2) ≤ C * (ε / (4 * C) + ε / (4 * C)) := by
              exact mul_le_mul_of_nonneg_left
                (add_le_add (min_le_right _ _) (htt.trans (min_le_right _ _))) hC.le
          _ = ε / 2 := by field_simp; ring
      exact aux _ _ _ hne (ho.trans hCb))
  have hle := (ENNReal.ofReal_le_ofReal_iff hηpos.le).1 (key.trans (hyh.gram i j))
  have heq : s⁻¹ ^ 2 * (ε / 2 * c * (t - h * s ^ 2 / 2 - (t - h * s ^ 2))) =
      ε * c * h / 4 := by
    have : s ≠ 0 := hs.1.ne'
    field_simp
    ring
  have hpos : 0 < ε * c * h := by positivity
  rw [heq] at hle
  linarith

end RicciFlow.Bamler.Structure
