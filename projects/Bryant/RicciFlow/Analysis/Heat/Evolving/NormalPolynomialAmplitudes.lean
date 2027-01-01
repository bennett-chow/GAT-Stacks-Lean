/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixSupport
import RicciFlow.Analysis.Heat.Evolving.NormalResidualAmplitudes

/-!
# Polynomial amplitudes and the two-term actual residual

The finite parametrix uses one smooth polynomial amplitude. Its exact residual
has a principal h^N term and a single annular h^-1 term. The annular amplitude
itself is smooth through equal times; no inverse gap occurs inside it. All
operators and coefficients remain the actual geometric ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual cutoff polynomial amplitude of the finite parametrix, defined
also at equal and reversed times without a singular gap factor. -/
def normalParametrixAmplitude (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) : ℝ :=
  normalCutoff g D ρ q * ∑ j ∈ Finset.range (N + 1), (q.1 - s) ^ j * ψ j q

/-- The single annular amplitude of the actual residual. Its dependence on the
gap is polynomial; the common inverse gap is kept outside this definition. -/
def normalAnnularAmplitude (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (q.1 - s) ^ j *
    ((q.1 - s) * coefficientHeatCommutator g (normalCutoff g D ρ) (ψ j) q +
      coefficientPhaseCommutator g (normalCutoff g D ρ) (ψ j) q)

omit [FiniteDimensional ℝ E] in
/-- Exact factorization of the actual finite parametrix by its single amplitude. -/
theorem normalParametrix_eq_gaussian_mul_amplitude
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) :
    normalParametrix g ψ D ρ N s q =
      gaussianPhase (Module.finrank ℝ E) (q.1 - s)
        ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
        normalParametrixAmplitude g ψ D ρ N s q := by
  unfold normalParametrix normalGaussianSum normalParametrixAmplitude
  ring

omit [FiniteDimensional ℝ E] in
/-- The actual finite polynomial amplitude is jointly smooth across equal times;
only its separate Gaussian factor is singular there. -/
theorem contMDiffOn_normalParametrixAmplitude
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V : Set (ℝ × M)) (ρ : ℝ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => normalParametrixAmplitude g ψ D ρ N z.1 z.2)
      {z | (z.2.1, z.2.2.1) ∈ V} := by
  have hgap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => z.2.1 - z.1) := contMDiff_snd.fst.sub contMDiff_fst
  have hj (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × (ℝ × (M × M)) => (z.2.1 - z.1) ^ j *
          (normalCutoff g D ρ z.2 * ψ j z.2)) {z | (z.2.1, z.2.2.1) ∈ V} :=
    (hgap.pow j).contMDiffOn.mul
      ((contMDiffOn_normalCutoff_mul g hD V ρ hS hzero (hψ j (by simpa using hj))).comp
        contMDiff_snd.contMDiffOn (fun _ hz => hz))
  have hsum : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => ∑ j ∈ Finset.range (N + 1),
        (z.2.1 - z.1) ^ j * (normalCutoff g D ρ z.2 * ψ j z.2))
      {z | (z.2.1, z.2.2.1) ∈ V} := by
    apply contMDiffOn_finsetSum
    exact hj
  apply hsum.congr
  intro z hz
  simp only [normalParametrixAmplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

omit [FiniteDimensional ℝ E] in
/-- The polynomial amplitude has the actual leading normalization at the
space-time diagonal, for every truncation order. -/
theorem normalParametrixAmplitude_diagonal
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (t : ℝ) (x : M)
    (hx : (t, x, x) ∈ D) (hψ : ψ 0 (t, x, x) = 1) :
    normalParametrixAmplitude g ψ D ρ N t (t, x, x) = 1 := by
  have hχ := normalCutoff_eq_one_of_distance_le g hρ hx (by
    simp only [riemannianEDistOf_self, ENNReal.toReal_zero]
    exact hρ.le)
  unfold normalParametrixAmplitude
  rw [hχ, one_mul]
  simp only [sub_self]
  rw [Finset.sum_eq_single 0]
  · simpa using hψ
  · intro j _ hj
    simp [zero_pow hj]
  · simp

/-- Away from the closed normal annulus, the combined error amplitude has a
full joint zero germ in both times and both spatial points. -/
theorem normalAnnularAmplitude_eventually_zero
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ContinuousOn (fun z : ℝ × (M × M) =>
      (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (N : ℕ) (s : ℝ) {q : ℝ × (M × M)} (hqV : (q.1, q.2.1) ∈ V)
    (hq : ¬ (q ∈ D ∧ ρ ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ∧
      (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ≤ 2 * ρ)) :
    (fun z : ℝ × (ℝ × (M × M)) => normalAnnularAmplitude g ψ D ρ N z.1 z.2)
      =ᶠ[𝓝 (s, q)] 0 := by
  have hz : ∀ᶠ z in 𝓝 q, ∀ j ∈ Finset.range (N + 1),
      coefficientHeatCommutator g (normalCutoff g D ρ) (ψ j) z = 0 ∧
      coefficientPhaseCommutator g (normalCutoff g D ρ) (ψ j) z = 0 := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact (normalCutoff_commutators_eventually_zero g hD V hρ hS hzero (ψ j) hqV hq).1.and
      (normalCutoff_commutators_eventually_zero g hD V hρ hS hzero (ψ j) hqV hq).2
  have hp := (continuous_snd.tendsto (s, q)).eventually hz
  filter_upwards [hp] with z hz
  change normalAnnularAmplitude g ψ D ρ N z.1 z.2 = 0
  unfold normalAnnularAmplitude
  apply Finset.sum_eq_zero
  intro j hj
  rw [(hz j hj).1, (hz j hj).2, mul_zero, add_zero, mul_zero]

variable [I.Boundaryless] [T2Space M]

/-- The combined annular amplitude is jointly smooth for every pair of times,
including equal times, on the original geometric base domain. -/
theorem contMDiffOn_normalAnnularAmplitude
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (hDJ : ∀ q ∈ D, q.1 ∈ J) (V : Set (ℝ × M)) (ρ : ℝ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => normalAnnularAmplitude g ψ D ρ N z.1 z.2)
      {z | (z.2.1, z.2.2.1) ∈ V} := by
  have hgap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => z.2.1 - z.1) := contMDiff_snd.fst.sub contMDiff_fst
  apply contMDiffOn_finsetSum
  intro j hj
  have hC := contMDiffOn_normalCutoff_commutators g hJ hg hD hDJ V ρ hS hzero
    (hψ j (by simpa using hj))
  exact (hgap.pow j).contMDiffOn.mul
    ((hgap.contMDiffOn.mul (hC.1.comp contMDiff_snd.contMDiffOn (fun _ hz => hz))).add
      (hC.2.comp contMDiff_snd.contMDiffOn (fun _ hz => hz)))

end HeatParametrix
