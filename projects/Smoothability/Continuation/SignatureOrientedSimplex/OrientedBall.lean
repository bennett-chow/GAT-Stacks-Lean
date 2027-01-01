import Continuation.SignatureRelativeSmooth.Simplex
import Continuation.SignatureTangentOrientation.Reversal

/-! A positive coordinate ball and its actual coefficient-one relative smooth simplex. -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace IndexTheory.DeRham

section FundamentalClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positively oriented smooth parametrisation, by an open set of `ℝ^{m+1}` containing the
closed unit ball and the simplex `τ(Δ^{m+1})`, of an open set of `M`: injective, open, smooth,
with derivative carrying the standard orientation of `ℝ^{m+1}` to the orientation `o`. These
are the test objects for the local behaviour of a fundamental class. -/
structure OrientedBallParam (m : ℕ) (o : ManifoldOrientation I M (m + 1)) where
  domain : Set (Fin (m + 1) → ℝ)
  isOpen_domain : IsOpen domain
  closedBall_subset : Metric.closedBall (0 : Fin (m + 1) → ℝ) 1 ⊆ domain
  tauMap_mem : ∀ x ∈ stdSimplexAff (m + 1), tauMap (m + 1) x ∈ domain
  toFun : (Fin (m + 1) → ℝ) → M
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) I ∞ toFun domain
  injOn : Set.InjOn toFun domain
  isOpen_image : ∀ U ⊆ domain, IsOpen U → IsOpen (toFun '' U)
  orientation_eq : ∀ y ∈ domain, ∃ e : (Fin (m + 1) → ℝ) ≃L[ℝ] TangentSpace I (toFun y),
    And (∀ v : Fin (m + 1) → ℝ, e v = mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I toFun y v)
      (Orientation.map (Fin (m + 1)) e.toLinearEquiv (Pi.basisFun ℝ (Fin (m + 1))).orientation =
        o.orientation (toFun y))

namespace OrientedBallParam

variable {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

/-- The oriented test simplex `ψ ∘ τ`. -/
def simplex : SmoothSimplex I M (m + 1) :=
  SmoothSimplex.ofContMDiffOn (ψ.toFun ∘ tauMap (m + 1))
    (ψ.isOpen_domain.preimage (contDiff_tauMap (m + 1)).continuous)
    (fun x hx => ψ.tauMap_mem x hx)
    (ψ.contMDiffOn.comp (contDiff_tauMap (m + 1)).contMDiff.contMDiffOn (fun _ hx => hx))

theorem simplex_apply (x : stdSimplexAff (m + 1)) :
    ψ.simplex.1 x = ψ.toFun (tauMap (m + 1) x) :=
  rfl

/-- The image `ψ(B̄(0, r))` of a closed ball. -/
def ballImage (r : ℝ) : Set M :=
  ψ.toFun '' Metric.closedBall 0 r

theorem simplex_face_not_mem {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) (i : Fin (m + 2))
    (x : stdSimplexAff m) : (ψ.simplex.face i).1 x ∈ (ψ.ballImage r)ᶜ := by
  rintro ⟨y, hy, hyx⟩
  have hr1 : r ≤ 1 := by
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  have h1 : tauMap (m + 1) (faceMap i x) ∈ ψ.domain :=
    ψ.tauMap_mem _ (faceMap_mem_stdSimplexAff i x.2)
  have h2 : y ∈ ψ.domain := ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 hy)
  have heq : y = tauMap (m + 1) (faceMap i x) := ψ.injOn h2 h1 hyx
  have hn := tauMap_faceMap_norm m i x
  rw [← heq] at hn
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  linarith

theorem simplex_mem_locRelCycles {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) :
    Finsupp.single ψ.simplex (1 : ℝ) ∈ locRelCycles I (ψ.ballImage r)ᶜ (m + 1) := by
  rw [mem_locRelCycles_succ, smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact single_mem_locChainsIn (fun x => ψ.simplex_face_not_mem hr i x) 1

/-- The chart image of a closed subball is compact even in a noncompact manifold. -/
theorem isCompact_ballImage {r : ℝ} (hr : r ≤ 1) : IsCompact (ψ.ballImage r) :=
  (isCompact_closedBall 0 r).image_of_continuousOn (ψ.contMDiffOn.continuousOn.mono
    ((Metric.closedBall_subset_closedBall hr).trans ψ.closedBall_subset))

end OrientedBallParam

/-- **Smooth fundamental class (topological characterisation).** `μ ∈ H_{m+1}(M)` is a
fundamental class for the orientation `o` when it is represented by a cycle `z` whose image in
`H_{m+1}(M, M ∖ ψ(B̄(0, r)))` is the class of the oriented test simplex `ψ ∘ τ`, for every
positively oriented ball parametrisation `ψ` and every small radius `0 < r < 1/(m+1)`. -/
def IsSmoothFundamentalClass {m : ℕ} (o : ManifoldOrientation I M (m + 1))
    (μ : smoothSingularHomology I M (m + 1)) : Prop :=
  ∃ z : smoothCycles I M (m + 1), And (smoothCycleClass (m + 1) z = μ)
    (∀ (ψ : OrientedBallParam m o) (r : ℝ) (_ : 0 < r) (hr : r < 1 / ((m : ℝ) + 1)),
      locRelClass I (ψ.ballImage r)ᶜ (m + 1) ⟨z, smoothCycles_le_locRelCycles _ _ z.2⟩ =
        locRelClass I (ψ.ballImage r)ᶜ (m + 1) ⟨Finsupp.single ψ.simplex 1,
          ψ.simplex_mem_locRelCycles hr⟩)

end FundamentalClass
end IndexTheory.DeRham
