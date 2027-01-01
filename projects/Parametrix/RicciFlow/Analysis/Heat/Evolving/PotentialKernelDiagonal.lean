/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionDiagonal
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelNormalRepresentation
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelSmoothSolutions
import RicciFlow.Geometry.Manifold.FiniteScalarModelObservation
import RicciFlow.Geometry.Metric.Family.ModelChange

/-! # Uniform intrinsic diagonal bounds for the full heat evolution -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open HeatParametrix RicciFlow.Analysis.Parabolic DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every full classical heat evolution is uniformly bounded on the original
intrinsic Cm space with exactly Cm input. Its time-diagonal error is linear in
the gap for C^(m+2) input. All constants are selected before the input and the
two times, and the entire original closed triangle is included. -/
theorem IsClassicalPotentialKernelCore.uniform_intrinsic_diagonal
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    (q₀ : SmoothRiemannianMetric I M) (m : ℕ) :
    (∃ C > 0, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
      ∀ s ∈ Icc a z, ∀ t ∈ Icc a z, s ≤ t →
      ∃ hS : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t),
        finiteCovariantNorm q₀ m (kernelEvolution g K s φ t) hS ≤
          C * finiteCovariantNorm q₀ m φ hφ) ∧
    (∃ C > 0, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ,
      ∀ s ∈ Icc a z, ∀ t ∈ Icc a z, s ≤ t →
      ∃ hS : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t),
        finiteCovariantNorm q₀ m (kernelEvolution g K s φ t - φ)
          (hS.sub (hφ.of_le (by simp))) ≤
          C * (t - s) * finiteCovariantNorm q₀ (m + 2) φ hφ) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let : T2Space (TangentBundle J M) := FiberBundle.totalSpace_t2Space
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨η, hη, G, hG, heG⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let GJ : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (G t)
  have hGJ := modelChangeMetric_contMDiffOn e G (Ioo (a - η) (z + η)) hG
  have hQJ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Qext) :=
    (contMDiff_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
      (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQext
  let b := stdOrthonormalBasis ℝ F
  have hcollar : Icc (a - η / 2) (z + η / 2) ⊆ Ioo (a - η) (z + η) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas b GJ isOpen_Ioo hGJ Qext
    hQJ.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - η / 2) (z + η / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJJ₀ := Ioo_subset_Icc_self.trans hcollar
  let N := Module.finrank ℝ F + m + 4
  have hN2 : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    have hd := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ F)
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hNm : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    have hd := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ F)
    linarith
  have hKG : IsClassicalPotentialKernelCore (fun r => modelChangeMetric e (g r)) Q a z K :=
    hK.identity_model_pullback Φ.symm (fun _ => rfl)
  have he (φ : M → ℝ) (hφ : Continuous φ) (s t : ℝ)
      (hs : s ∈ Icc a z) (ht : t ∈ Icc s z) :
      kernelEvolution g K s φ t = d.continuousDataSolution b (modelChangeMetric e q₀)
        GJ Qext N a z s t φ := by
    rw [← kernelEvolution_identity_model_pullback Φ.symm (fun _ => rfl) g K s φ]
    exact hKG.eq_normal_solution b (modelChangeMetric e q₀) GJ isOpen_Ioo isOpen_Ioo hGJ
      Qext hQJ.contMDiffOn d hN2 hKJ hJJ₀
      (fun r hr => congrArg (modelChangeMetric e) (heG r hr)) (fun r hr => heQ hr)
      hs ht φ hφ
  obtain ⟨A, hA, hb⟩ := d.continuousDataSolution_uniform_bound b (modelChangeMetric e q₀)
    GJ isOpen_Ioo isOpen_Ioo hGJ Qext hQJ.contMDiffOn hNm hKJ hJJ₀
  obtain ⟨L, hL, hl⟩ := d.continuousDataSolution_uniform_gap_bound b (modelChangeMetric e q₀)
    GJ isOpen_Ioo isOpen_Ioo hGJ Qext hQJ.contMDiffOn hNm hKJ hJJ₀
  obtain ⟨D, hD, hd⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover m
  obtain ⟨B, hB, hb₂⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover
    (m + 2)
  constructor
  · refine ⟨D * A * D, mul_pos (mul_pos hD (by linarith)) hD, ?_⟩
    intro φ hφ s hs t ht hst
    have hφJ := scalarContMDiff_modelChange e m hφ
    obtain ⟨hU, hn⟩ := hb φ hφJ s hs t ht hst
    have heU := he φ hφ.continuous s t hs ⟨hst, ht.2⟩
    have hSJ := hU.congr (fun x => congrFun heU x)
    have hS : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t) :=
      (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hSJ
    refine ⟨hS, ?_⟩
    have hnorm := (hd _ hS hSJ).1
    rw [finiteChartJetObservation_congr d.cores m hSJ hU heU] at hnorm
    calc
      _ ≤ D * ‖finiteChartJetObservation d.cores m _ hU‖ := hnorm
      _ ≤ D * (A * ‖finiteChartJetObservation d.cores m φ hφJ‖) :=
        mul_le_mul_of_nonneg_left hn hD.le
      _ ≤ D * (A * (D * finiteCovariantNorm q₀ m φ hφ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hd φ hφ hφJ).2 (by linarith)) hD.le
      _ = (D * A * D) * finiteCovariantNorm q₀ m φ hφ := by ring
  · refine ⟨D * L * B, mul_pos (mul_pos hD (by linarith)) hB, ?_⟩
    intro φ hφ s hs t ht hst
    have hφJ := scalarContMDiff_modelChange e (m + 2) hφ
    have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ := hφ.of_le (by simp)
    have hφmJ : ContMDiff J 𝓘(ℝ, ℝ) m φ := hφJ.of_le (by simp)
    obtain ⟨hU, hn⟩ := hl φ hφJ s hs t ht hst
    have heU := he φ hφ.continuous s t hs ⟨hst, ht.2⟩
    have hSJ := hU.congr (fun x => congrFun heU x)
    have hS : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t) :=
      (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hSJ
    refine ⟨hS, ?_⟩
    have hnorm := (hd _ (hS.sub hφm) (hSJ.sub hφmJ)).1
    change finiteCovariantNorm q₀ m (kernelEvolution g K s φ t - φ) (hS.sub hφm) ≤
      D * ‖finiteChartJetObservation d.cores m (kernelEvolution g K s φ t - φ)
        (hSJ.sub hφmJ)‖ at hnorm
    rw [finiteChartJetObservation_sub d.cores m _ _ hSJ hφmJ,
      finiteChartJetObservation_congr d.cores m hSJ hU heU] at hnorm
    calc
      _ ≤ D * ‖finiteChartJetObservation d.cores m _ hU -
          finiteChartJetObservation d.cores m φ hφmJ‖ := hnorm
      _ ≤ D * (L * (t - s) * ‖finiteChartJetObservation d.cores (m + 2) φ hφJ‖) :=
        mul_le_mul_of_nonneg_left hn hD.le
      _ ≤ D * (L * (t - s) * (B * finiteCovariantNorm q₀ (m + 2) φ hφ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hb₂ φ hφ hφJ).2
            (mul_nonneg (by linarith) (sub_nonneg.mpr hst))) hD.le
      _ = (D * L * B) * (t - s) * finiteCovariantNorm q₀ (m + 2) φ hφ := by ring

/-- The actual full evolution converges to every fixed C^(m+2) input in
the original intrinsic Cm norm, uniformly in both admissible endpoint times.
In particular this applies to every smooth input and every finite order. -/
theorem IsClassicalPotentialKernelCore.uniform_intrinsic_diagonal_limit
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    (q₀ : SmoothRiemannianMetric I M) (m : ℕ) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a z, ∀ t ∈ Icc a z, s ≤ t → t - s < δ →
      ∃ hS : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t),
        finiteCovariantNorm q₀ m (kernelEvolution g K s φ t - φ)
          (hS.sub (hφ.of_le (by simp))) < ε := by
  obtain ⟨C, hC, hb⟩ := (hK.uniform_intrinsic_diagonal haz hg hQ q₀ m).2
  let B := C * finiteCovariantNorm q₀ (m + 2) φ hφ
  have hB : 0 ≤ B := mul_nonneg hC.le (finiteCovariantNorm_nonneg q₀ _ φ hφ)
  intro ε hε
  refine ⟨ε / (B + 1), div_pos hε (by positivity), ?_⟩
  intro s hs t ht hst hgap
  obtain ⟨hS, hn⟩ := hb φ hφ s hs t ht hst
  refine ⟨hS, hn.trans_lt ?_⟩
  have hh := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp hgap
  calc
    C * (t - s) * finiteCovariantNorm q₀ (m + 2) φ hφ = B * (t - s) := by dsimp [B]; ring
    _ ≤ (t - s) * (B + 1) := by nlinarith
    _ < ε := hh

end RicciFlow.Analysis.Heat.Evolving
