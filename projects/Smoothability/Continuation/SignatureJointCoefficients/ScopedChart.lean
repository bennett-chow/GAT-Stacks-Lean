import Continuation.SignatureJointDensity.Exponential
import Continuation.SignatureJointCoefficients.ProductRestriction

/-! Restrict the original density chart to a prescribed open source neighborhood. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The same actual density and inverse chart can be localized simultaneously inside
prescribed source and target neighborhoods, with a product source and positive margin. -/
theorem exists_expMap_trivialization_density_chart_within (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet)
    {O : Set (M × M)} (hO : IsOpen O) (hcO : (c, c) ∈ O)
    {W : Set (M × E)} (hW : IsOpen W) (hcW : (c, 0) ∈ W) :
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧ χ.source ⊆ W ∧ χ.target ⊆ O ∧
        (∀ z ∈ χ.source, χ z = (z.1, Φ z.1 z.2)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target ∧
        (S ×ˢ Metric.closedBall 0 r ⊆ χ.source) ∧
        (∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ x ∈ S, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) ∧
        (∀ z ∈ χ.source, 0 < paramDensity g (Φ z.1) z.2) ∧
        (∀ z ∈ χ.source, 0 < normalizedParamDensity g (Φ z.1) z.2) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z => normalizedParamDensity g (Φ z.1) z.2) χ.source ∧
        ∀ x ∈ S, normalizedParamDensity g (Φ x) 0 = 1 := by
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S₀, -, hcS₀, hS₀e, r₀, hr₀, χ₀, hs₀, ht₀, hf₀, hsm₀, hi₀, -, hdom₀,
    hb₀, -, hpos₀, hJpos₀, hJ₀, hJzero₀⟩ :=
    exists_expMap_trivialization_density_chart g e hc hO hcO
  have hcχ₀ : (c, (0 : E)) ∈ χ₀.source := by
    rw [hs₀]
    exact ⟨hcS₀, Metric.mem_ball_self (mul_pos (by norm_num) hr₀)⟩
  obtain ⟨S, hS, hcS, r, hr, χ, hs, hsub, ht, hf, hi, hmargin⟩ :=
    χ₀.exists_restrOpen_prod_ball hcχ₀ hW hcW
  have hzero (x : M) (hx : x ∈ S) : (x, (0 : E)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩
  have hSS : S ⊆ S₀ := fun x hx => (hs₀ ▸ (hsub (hzero x hx)).1).1
  have hforward (z : M × E) (hz : z ∈ χ.source) : χ z = (z.1, Φ z.1 z.2) :=
    (hf z).trans (hf₀ z (hsub hz).1)
  refine ⟨S, hS, hcS, hSS.trans hS₀e, r, hr, χ, hs,
    fun z hz => (hsub hz).2, ht.trans ht₀, hforward, ?_, ?_, hmargin,
    fun z hz => hdom₀ z (hsub hz).1, ?_, ?_,
    fun z hz => hpos₀ z (hsub hz).1, fun z hz => hJpos₀ z (hsub hz).1,
    hJ₀.mono (fun z hz => (hsub hz).1), fun x hx => hJzero₀ x (hSS hx)⟩
  · exact (hsm₀.mono (fun z hz => (hsub hz).1)).congr (fun z _ => hf z)
  · exact (hi₀.mono ht).congr (fun q _ => hi q)
  · intro q hq
    rw [hi q]
    exact hb₀ q (ht hq)
  · intro x hx
    have hz := hzero x hx
    have heq : χ (x, (0 : E)) = (x, x) := by
      rw [hforward _ hz]
      dsimp only [Φ]
      rw [map_zero, expMap_zero]
    refine ⟨heq ▸ χ.map_source hz, ?_⟩
    rw [← heq]
    exact χ.left_inv hz

end DifferentialGeometry.Geometry.Riemannian.Exponential
