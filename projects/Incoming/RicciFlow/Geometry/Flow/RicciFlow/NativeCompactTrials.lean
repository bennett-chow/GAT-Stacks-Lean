/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicTests
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Helpers.TimeDerivative

/-! # Compact trials with proper heat residual bounds -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single cutoff sequence works for every locally smooth forcing on O.
Each trial has a finite residual bound on any fixed proper interval,
with no uniformity over the cutoffs or over the time windows. -/
def nativeCompactTrialsContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (O : TopologicalSpace.Opens M) : Prop :=
  IsSolutionOn S →
    ∃ χ : ℕ → C^∞⟮I, M; ℝ⟯,
      (∀ j, HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ O ∧ ∀ x, χ j x ∈ Icc 0 1) ∧
      (∀ x ∈ (O : Set M), ∀ᶠ j in atTop, χ j x = 1) ∧
      ∀ (j : ℕ) (f : ℝ → M → ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ (O : Set M)) →
        ∃ Y : ℝ → C^∞⟮I, M; ℝ⟯,
          (∀ t ∈ D.regular, ∀ x, Y t x = χ j x * f t x) ∧
          ∀ s b d : ℝ, b < d → Ico s d ⊆ D.regular →
            nativeBoundedTrial s b d Y ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x,
              |deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x| ≤ C

open DifferentialGeometry.Analysis
open private laplacian_jointContinuousOn from RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
open private laplace_off from RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private lemma compact_trial_bounds (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (Y : ℝ → Sc) (hy : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Y p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (K : Set M) (hk : IsCompact K) (hs : ∀ t, tsupport (Y t) ⊆ K)
    (s b d : ℝ) (hb : b < d) (hr : Ico s d ⊆ D.regular) :
    nativeBoundedTrial s b d Y ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x,
      |deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x| ≤ C := by
  have hreg : Icc s b ⊆ D.regular := fun _ h => hr ⟨h.1, h.2.trans_lt hb⟩
  have hi : Icc s b ×ˢ K ⊆ D.regular ×ˢ (univ : Set M) :=
    fun _ h => ⟨hreg h.1, mem_univ _⟩
  have hz (x : M) (hx : x ∉ K) (t : ℝ) : Y t x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hs t x) hx)
  have hprod := isCompact_Icc (a := s) (b := b) |>.prod hk
  constructor
  · refine ⟨hy.continuousOn.mono (fun _ h => ⟨hreg h.1, h.2⟩),
      hy.mono (fun _ h => ⟨hr ⟨h.1.1.le, h.1.2⟩, h.2⟩), ?_⟩
    obtain ⟨L, hl⟩ := hprod.exists_bound_of_continuousOn (hy.continuousOn.mono hi)
    refine ⟨max L 0, fun r h x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hl (r,x) ⟨h, hx⟩).trans (le_max_left _ _)
    rw [hz x hx, abs_zero]
    exact le_max_right _ _
  have hd : ContinuousOn (fun p : ℝ × M => deriv (fun t => Y t p.2) p.1)
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact (Pro.MovingMass.contMDiffAt_time_deriv
      ((hy p hp).contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))).continuousAt
        |>.continuousWithinAt
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hsm : CovectorWeakNorm.JointSmoothOn D.regular S.family.metric (fun _ => 0) := by
    refine ⟨fun z i j =>
      hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl z i j, ?_⟩
    exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  have hl := laplacian_jointContinuousOn S.family.metric _ D.regular_isOpen hsm Y hy
  obtain ⟨C, hc⟩ := hprod.exists_bound_of_continuousOn ((hd.sub hl).mono hi)
  refine ⟨max C 0, le_max_right _ _, fun r h x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hc (r,x) ⟨⟨h.1.le, h.2⟩, hx⟩).trans (le_max_left _ _)
  rw [funext (hz x hx), deriv_const, laplace_off _ _ (mt (@hs r x) hx), sub_zero, abs_zero]
  exact le_max_right _ _

/-- First take one compact exhaustion of O, independent of f. Extend
the product smoothly across its complement by local vanishing. -/
theorem native_compact_trials (S : SolutionOn (I := I) (M := M) D)
    (O : TopologicalSpace.Opens M) : nativeCompactTrialsContract S O := by
  classical
  intro hS
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace H O
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I O.isOpen)
  let K := CompactExhaustion.choice ↥O
  choose χ hχ hc ht hb he using fun j =>
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      ((K.isCompact j).image (continuous_subtype_val (p := fun x => x ∈ (O : Set M))))
      O.isOpen (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  refine ⟨fun j => ⟨χ j, hχ j⟩, fun j => ⟨hc j, ht j, hb j⟩, ?_, ?_⟩
  · intro x hx
    let y : O := ⟨x, hx⟩
    obtain ⟨k, hk⟩ := K.exists_mem y
    filter_upwards [eventually_ge_atTop k] with j hj
    exact ((eventually_nhdsSet_iff_forall.mp (he j)) x
      ⟨y, K.subset hj hk, rfl⟩).self_of_nhds
  intro j f hf
  let F (p : ℝ × M) := χ j p.2 * f p.1 p.2
  have hF (p : ℝ × M) (hp : p.1 ∈ D.regular) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F p := by
    by_cases hx : p.2 ∈ (O : Set M)
    · exact ((hχ j).comp contMDiff_snd p).mul ((hf p ⟨hp, hx⟩).contMDiffAt
        ((D.regular_isOpen.prod O.isOpen).mem_nhds ⟨hp, hx⟩))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@ht j p.2) hx)
    filter_upwards [continuous_snd.continuousAt.eventually hz] with q hq
    change χ j q.2 * f q.1 q.2 = 0
    rw [hq, Pi.zero_apply, zero_mul]
  have hd (t : ℝ) (h : t ∈ D.regular) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => F (t,x)) :=
    fun x => (hF (t,x) h).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  let Y : ℝ → Sc := fun t => if h : t ∈ D.regular then ⟨_, hd t h⟩ else 0
  have hy (t : ℝ) (h : t ∈ D.regular) (x : M) : Y t x = χ j x * f t x := by
    have ht' : Y t = (⟨_, hd t h⟩ : Sc) := dite_eq_left h
    rw [ht']
    rfl
  refine ⟨Y, hy, compact_trial_bounds S hS Y ?_ _ (hc j) ?_⟩
  · apply ContMDiffOn.congr (f := F) (fun p hp => (hF p hp.1).contMDiffWithinAt)
    exact fun p hp => hy p.1 hp.1 p.2
  intro t
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  by_cases h : t ∈ D.regular
  · rw [hy t h, image_eq_zero_of_notMem_tsupport hn, zero_mul]
  simp [Y, h]

end DifferentialGeometry.PDE.RicciFlow
end
