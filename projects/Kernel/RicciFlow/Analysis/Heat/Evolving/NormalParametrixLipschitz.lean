/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGapBound

/-!
# Closed-interval time control for the actual parametrix

A uniform Lipschitz constant in later time includes the true input value at
the time diagonal. Exactly two additional finite input derivatives suffice.
The same retained atlas and finite chart cores occur throughout.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- A single constant chosen before the input controls the actual curve on
all later times in the slab, including its original-input diagonal value. -/
theorem NormalParametrixAtlas.exists_uniform_operatorJetCurve_lipschitz
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {T : Set ℝ} (hT : IsCompact T) (hTJ : T ⊆ J) (hconv : Convex ℝ T) (N m : ℕ) :
    ∃ C : ℝ≥0, ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ),
      ∃ hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ s ∈ T,
        LipschitzOnWith (C * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖₊)
          (d.operatorJetCurveWithDiagonal b g Q hJ N m s φ hφm) (T ∩ Ici s) := by
  classical
  obtain ⟨Cd, hCd, hd⟩ := d.exists_uniform_operatorJetCurve_derivative_bound
    b g hJ₀ hg Q hQ hJ hJJ₀ hT hTJ hconv N m
  obtain ⟨Cg, hCg, hgaps⟩ := d.exists_uniform_operatorJetCurve_gap_bound
    b g hJ₀ hg Q hQ hJ hJJ₀ hT hTJ hconv N m
  let C : ℝ≥0 := ⟨max Cd Cg, hCd.trans (le_max_left _ _)⟩
  refine ⟨C, ?_⟩
  intro φ hφ
  obtain ⟨hφm, hgap⟩ := hgaps φ hφ
  refine ⟨hφm, ?_⟩
  intro s hs
  let f := d.operatorJetCurveWithDiagonal b g Q hJ N m s φ hφm
  let u := d.operatorJetCurve b g Q hJ N m s φ hφ.continuous
  let B := (C : ℝ) * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
  have heq {r : ℝ} (hr : s < r) : f r = u r :=
    Function.update_of_ne hr.ne' _ _
  have hordered (v : ℝ) (hv : v ∈ T ∩ Ici s) (w : ℝ) (hw : w ∈ T ∩ Ici s)
      (hvw : v ≤ w) : ‖f w - f v‖ ≤ B * (w - v) := by
    by_cases hvs : v = s
    · subst v
      have hh := hgap s hs w hw.1 hw.2
      have hsval : f s = finiteChartJetObservation d.cores m φ hφm := by
        simp only [f, operatorJetCurveWithDiagonal, Function.update_self]
      rw [hsval]
      calc
        _ ≤ Cg * (w - s) * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ := hh
        _ ≤ B * (w - s) := by
          change Cg * (w - s) * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ ≤
            max Cd Cg * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ * (w - s)
          simpa only [mul_assoc, mul_comm, mul_left_comm] using
            mul_le_mul_of_nonneg_right (le_max_right Cd Cg)
              (mul_nonneg (sub_nonneg.mpr hw.2)
                (norm_nonneg (finiteChartJetObservation d.cores (m + 2) φ hφ)))
    · have hsv : s < v := lt_of_le_of_ne hv.2 (Ne.symm hvs)
      have hsw : s < w := hsv.trans_le hvw
      rw [heq hsv, heq hsw]
      have hseg : Icc v w ⊆ T := hconv.ordConnected.out hv.1 hw.1
      have hwithin (r : ℝ) (hr : r ∈ Icc v w) :
          HasDerivWithinAt u (deriv u r) (Icc v w) r := by
        obtain ⟨_, hrD, _⟩ := hd φ hφ s hs r (hseg hr) (hsv.trans_le hr.1)
        exact hrD.differentiableAt.hasDerivAt.hasDerivWithinAt
      apply norm_image_sub_le_of_norm_deriv_le_segment' hwithin ?_ w ⟨hvw, le_rfl⟩
      intro r hr
      obtain ⟨_, hrD, hrB⟩ := hd φ hφ s hs r
        (hseg ⟨hr.1, hr.2.le⟩) (hsv.trans_le hr.1)
      rw [hrD.deriv]
      exact hrB.trans (mul_le_mul_of_nonneg_right (le_max_left Cd Cg) (norm_nonneg _))
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [dist_eq_norm, Real.dist_eq]
  change ‖f v - f w‖ ≤ B * |v - w|
  rcases le_total v w with hvw | hwv
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hvw), neg_sub]
    exact hordered v hv w hw hvw
  · rw [abs_of_nonneg (sub_nonneg.mpr hwv)]
    exact hordered w hw v hv hwv

end HeatParametrix
