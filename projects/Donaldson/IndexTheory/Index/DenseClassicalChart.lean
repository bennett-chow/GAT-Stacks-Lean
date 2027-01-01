import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 400000
namespace IndexTheory.Index.DenseClassicalChart
open Filter Set
open scoped Topology BoundedContinuousFunction

variable {S X E F : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth derivative compatibility on one dense input class extends to the
same completed input. Both limits are taken along one original sequence;
no differentiability of the completed chart is assumed. -/
theorem hasFDerivAt_of_dense_charts
    (e : S → X) (he : DenseRange e)
    (T₀ : X → (E →ᵇ F)) (T₁ : X → (E →ᵇ (E →L[ℝ] F)))
    (h₀ : Continuous T₀) (h₁ : Continuous T₁)
    (hs : ∀ s y, HasFDerivAt (T₀ (e s)) (T₁ (e s) y) y)
    (u : X) (y : E) : HasFDerivAt (T₀ u) (T₁ u y) y := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (he u)
  choose sn hsn using hz
  have hseq : Tendsto (fun n => e (sn n)) atTop (𝓝 u) :=
    ht.congr (fun n => (hsn n).symm)
  have hder := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((h₁.tendsto u).comp hseq)
  have hval := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((h₀.tendsto u).comp hseq)
  exact hasFDerivAt_of_tendstoUniformly hder (fun n x => hs (sn n) x)
    (fun x => hval.tendsto_at x) y

/-- A continuous completed derivative chart, certified only on the original
dense class, gives genuine C1 regularity of the completed value chart. -/
theorem contDiff_one_of_dense_charts
    (e : S → X) (he : DenseRange e)
    (T₀ : X → (E →ᵇ F)) (T₁ : X → (E →ᵇ (E →L[ℝ] F)))
    (h₀ : Continuous T₀) (h₁ : Continuous T₁)
    (hs : ∀ s y, HasFDerivAt (T₀ (e s)) (T₁ (e s) y) y)
    (u : X) : ContDiff ℝ 1 (T₀ u) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨T₁ u, (T₁ u).continuous,
    hasFDerivAt_of_dense_charts e he T₀ T₁ h₀ h₁ hs u⟩

/-- Two successive smooth derivative identities on one dense class give C2.
The ordered second derivative is a real continuous linear map into first
operators; no symmetry or mixed-partial permutation is a premise. -/
theorem contDiff_two_of_dense_charts
    (e : S → X) (he : DenseRange e)
    (T₀ : X → (E →ᵇ F)) (T₁ : X → (E →ᵇ (E →L[ℝ] F)))
    (T₂ : X → (E →ᵇ (E →L[ℝ] (E →L[ℝ] F))))
    (h₀ : Continuous T₀) (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (hs₀ : ∀ s y, HasFDerivAt (T₀ (e s)) (T₁ (e s) y) y)
    (hs₁ : ∀ s y, HasFDerivAt (T₁ (e s)) (T₂ (e s) y) y)
    (u : X) : ContDiff ℝ 2 (T₀ u) ∧
      (∀ y, HasFDerivAt (T₀ u) (T₁ u y) y) ∧
      (∀ y, HasFDerivAt (T₁ u) (T₂ u y) y) := by
  have hfirst := hasFDerivAt_of_dense_charts e he T₀ T₁ h₀ h₁ hs₀ u
  have hsecond := hasFDerivAt_of_dense_charts e he T₁ T₂ h₁ h₂ hs₁ u
  refine ⟨?_,hfirst,hsecond⟩
  exact (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨T₁ u,contDiff_one_of_dense_charts e he T₁ T₂ h₁ h₂ hs₁ u,hfirst⟩

end IndexTheory.Index.DenseClassicalChart
#lint- only unusedArguments simpNF synTaut
