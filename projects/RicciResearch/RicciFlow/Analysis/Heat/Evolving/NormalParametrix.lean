/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCutoff
import RicciFlow.Analysis.Heat.Parametrix.GaussianRegularity

/-!
# The actual finite normal parametrix and its joint regularity

The coefficients depend on time, pole and observation point, independently of
the earlier time. The actual normal-distance cutoff extends the finite sum to
all spatial pairs. Smoothness is joint in both times and both points for a
strictly positive gap. This module assembles supplied smooth coefficients;
their actual geometric construction and residual equation are separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The finite Gaussian sum with actual squared-distance phase. The coefficient
sequence does not depend on the earlier time `s`. -/
def normalGaussianSum (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) : ℝ :=
  gaussianPhase (Module.finrank ℝ E) (q.1 - s)
    ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
    ∑ j ∈ Finset.range (N + 1), (q.1 - s) ^ j * ψ j q

/-- The actual finite parametrix, cut off in normal distance and extended by
zero outside the chosen normal domain. -/
def normalParametrix (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) : ℝ :=
  normalCutoff g D ρ q * normalGaussianSum g ψ N s q

/-- Joint smoothness of the finite Gaussian sum at a positive gap and a point
where the actual phase and the finitely many amplitudes are smooth. -/
theorem contMDiffAt_normalGaussianSum (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (N : ℕ) {p : ℝ × (ℝ × (M × M))}
    (hp : p.1 < p.2.1)
    (hS : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) p.2)
    (hψ : ∀ j ≤ N, ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) p.2) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => normalGaussianSum g ψ N z.1 z.2) p := by
  have hh : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => z.2.1 - z.1) p :=
    contMDiffAt_snd.fst.sub contMDiffAt_fst
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => (z.2.1 - z.1,
        (riemannianEDistOf (g z.2.1) z.2.2.1 z.2.2.2).toReal ^ 2)) p :=
    (contMDiffAt_prod_module_iff _).mpr ⟨hh, hS.comp p contMDiffAt_snd⟩
  have hphase := (contDiffAt_gaussianPhase (Module.finrank ℝ E)
    (sub_pos.mpr hp)).comp_contMDiffAt hpair
  apply hphase.mul
  apply contMDiffAt_finsetSum
  intro j hj
  exact (hh.pow j).mul ((hψ j (by simpa using hj)).comp p contMDiffAt_snd)

/-- Joint smoothness of the finite parametrix follows from interior smoothness
and the proved zero collar. The latter is supplied by the actual normal-tube
theorem in the geometric constructor. -/
theorem contMDiffOn_normalParametrix (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (V : Set (ℝ × M)) (ρ : ℝ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => normalParametrix g ψ D ρ N z.1 z.2)
      {z | z.1 < z.2.1 ∧ (z.2.1, z.2.2.1) ∈ V} := by
  intro p hp
  by_cases hq : p.2 ∈ D
  · have hχ := (contMDiffOn_normalCutoff_interior g hD ρ hS).contMDiffAt (hD.mem_nhds hq)
    exact ((hχ.comp p contMDiffAt_snd).mul
      (contMDiffAt_normalGaussianSum g ψ N hp.1 (hS.contMDiffAt (hD.mem_nhds hq))
        (fun j hj => (hψ j hj).contMDiffAt (hD.mem_nhds hq)))).contMDiffWithinAt
  · have hχ := (hzero p.2 hp.2 hq).comp_tendsto continuous_snd.continuousAt
    have heq : (fun z : ℝ × (ℝ × (M × M)) => normalParametrix g ψ D ρ N z.1 z.2)
        =ᶠ[𝓝 p] 0 := by
      filter_upwards [hχ] with z hz
      change normalCutoff g D ρ z.2 = 0 at hz
      simp only [normalParametrix, hz, Pi.zero_apply, zero_mul]
    exact (contMDiffAt_const.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- The parametrix agrees with its uncut finite sum on the inner normal tube. -/
theorem normalParametrix_eq_sum_of_distance_le (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))}
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (s : ℝ) {q : ℝ × (M × M)} (hq : q ∈ D)
    (hd : (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ≤ ρ) :
    normalParametrix g ψ D ρ N s q = normalGaussianSum g ψ N s q := by
  rw [normalParametrix, normalCutoff_eq_one_of_distance_le g hρ hq hd, one_mul]

/-- Outside the normal domain the actual parametrix is zero. -/
theorem normalParametrix_eq_zero_of_notMem (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))}
    (ρ : ℝ) (N : ℕ) (s : ℝ) {q : ℝ × (M × M)} (hq : q ∉ D) :
    normalParametrix g ψ D ρ N s q = 0 := by
  rw [normalParametrix, normalCutoff_eq_zero_of_notMem g ρ hq, zero_mul]

/-- A zero germ of the actual cutoff gives a zero germ of the whole finite
parametrix, with no hypothesis on the amplitude outside the normal domain. -/
theorem normalParametrix_eventually_zero
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (s : ℝ) {q : ℝ × (M × M)}
    (hzero : normalCutoff g D ρ =ᶠ[𝓝 q] 0) :
    normalParametrix g ψ D ρ N s =ᶠ[𝓝 q] 0 := by
  filter_upwards [hzero] with z hz
  simp only [normalParametrix, hz, Pi.zero_apply, zero_mul]

end HeatParametrix
