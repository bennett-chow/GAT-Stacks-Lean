import Continuation.SignatureJointPhase.Joint
import Continuation.SignatureJointPhase.DensityDerivative
import Continuation.DiracRadialDensity.PhaseRadial
import Continuation.SignatureJointDensity.Germ

/-! The actual logarithmic phase on a common original exponential product chart. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual phase satisfies its energy, eikonal and radial gradient identities throughout
the common chart. The actual normalized density has the unrestricted time-one derivative
given by that same phase Laplacian; no smaller point-dependent radius is introduced. -/
theorem radial_normalPhase_of_expMap_product_chart (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (χ : OpenPartialHomeomorph (M × E) (M × M))
    {S : Set M} {U : Set E} (hs : χ.source = S ×ˢ U) (hSe : S ⊆ e.baseSet)
    (hzero : (0 : E) ∈ U) (hstar : StarConvex ℝ 0 U)
    (hf : ∀ z ∈ χ.source, χ z = (z.1, expMap g z.1 (e.symmL ℝ z.1 z.2)))
    (hχ : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source)
    (hi : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target)
    (hd : ∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x ∈ S, ∀ v ∈ U,
      let Φ : E → M := fun w => expMap g x (e.symmL ℝ x w)
      let φ := normalPhase x ((e.symmL ℝ x) '' U)
      φ (Φ v) = (1 / 2 : ℝ) * g.inner x (e.symmL ℝ x v) (e.symmL ℝ x v) ∧
      ‖mgradient I φ (Φ v)‖ ^ 2 = 2 * φ (Φ v) ∧
      mgradient I φ (Φ v) = mfderiv 𝓘(ℝ, E) I Φ v v ∧
      HasDerivAt (fun t : ℝ => normalizedParamDensity g Φ (t • v))
        ((laplaceBeltrami I φ (Φ v) - (Module.finrank ℝ E : ℝ)) *
          normalizedParamDensity g Φ v) 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro x hx v hv
  let Φ : E → M := fun w => expMap g x (e.symmL ℝ x w)
  let φ := normalPhase x ((e.symmL ℝ x) '' U)
  have hn := (normalPhase_of_expMap_product_chart g e χ hs hSe hzero hstar hf hχ hi hd).1 x hx
  have hb : ∀ z ∈ χ.source, (χ z).1 = z.1 := fun z hz => congrArg Prod.fst (hf z hz)
  let ψ := χ.slice hb x
  let L := (e.continuousLinearEquivAt ℝ x (hSe hx)).symm
  have hL (w : E) : L w = e.symmL ℝ x w :=
    congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) (hSe hx)) w
  have hsource : ψ.source = U := by
    ext w
    change (x, w) ∈ χ.source ↔ w ∈ U
    simp only [hs, mem_prod, hx, true_and]
  have hformula (w : E) (hw : w ∈ ψ.source) : ψ w = Φ w :=
    congrArg Prod.snd (hf (x, w) hw)
  have hnative (w : E) (hw : w ∈ ψ.source) : ψ w = riemannianExp I M x (L w) := by
    rw [hformula w hw, hL]
    exact congrFun (expMap_eq_riemannianExp g x) _
  have hmem (w : E) (hw : w ∈ ψ.source) : L w ∈ (e.symmL ℝ x) '' U :=
    ⟨w, hsource ▸ hw, (hL w).symm⟩
  have hvψ : v ∈ ψ.source := hsource.symm ▸ hv
  have hY (w : E) (hw : w ∈ ψ.source) :
      mgradient I φ (ψ w) = mfderiv 𝓘(ℝ, E) I ψ w w :=
    mgradient_normalPhase_eq_mfderiv hn ψ L hmem hnative hw
  have hgerm (w : E) (hw : w ∈ ψ.source) : Φ =ᶠ[𝓝 w] (ψ : E → M) :=
    Filter.eventually_of_mem (ψ.open_source.mem_nhds hw) fun u hu => (hformula u hu).symm
  have hJgerm : normalizedParamDensity g Φ =ᶠ[𝓝 v] normalizedParamDensity g ψ := by
    filter_upwards [ψ.open_source.mem_nhds hvψ] with w hw
    exact normalizedParamDensity_congr_of_eventuallyEq g (hgerm w hw)
      (hgerm 0 (hsource.symm ▸ hzero))
  have hΦ : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ ψ.source := χ.contMDiffOn_slice hb hχ x
  have hinv : ContMDiffOn I 𝓘(ℝ, E) ∞ ψ.symm ψ.target := χ.contMDiffOn_slice_symm hb hi x
  refine ⟨?_, ?_, ?_, ?_⟩
  · change normalPhase x ((e.symmL ℝ x) '' U)
      (expMap g x (e.symmL ℝ x v)) = _
    rw [expMap_eq_riemannianExp, normalPhase_riemannianExp hn ⟨v, hv, rfl⟩,
      ← real_inner_self_eq_norm_sq]
    rfl
  · apply norm_mgradient_normalPhase_sq hn
    exact ⟨e.symmL ℝ x v, ⟨v, hv, rfl⟩, (congrFun (expMap_eq_riemannianExp g x) _).symm⟩
  · have h := hY v hvψ
    have hD := (hgerm v hvψ).mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I)
    have hDv := congrArg (fun A => A v) hD
    change mfderiv 𝓘(ℝ, E) I Φ v v = mfderiv 𝓘(ℝ, E) I ψ v v at hDv
    rw [← hDv] at h
    change (mgradient I φ (ψ v) : E) = mfderiv 𝓘(ℝ, E) I Φ v v at h
    rw [hformula v hvψ] at h
    exact h
  · have h := hasDerivAt_normalizedParamDensity_radial_one g ψ
      (hΦ.of_le (by simp)) (hinv.of_le (by simp)) (mgradient I φ) hY hvψ
    change HasDerivAt (fun t : ℝ => normalizedParamDensity g ψ (t • v))
      ((laplaceBeltrami I φ (ψ v) - (Module.finrank ℝ E : ℝ)) *
        normalizedParamDensity g ψ v) 1 at h
    rw [hformula v hvψ, ← hJgerm.eq_of_nhds] at h
    apply h.congr_of_eventuallyEq
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 1) (𝓝 v) := by
      have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      have hcont := hc.continuousAt (x := (1 : ℝ))
      change Tendsto (fun t : ℝ => t • v) (𝓝 1) (𝓝 ((1 : ℝ) • v)) at hcont
      rw [one_smul] at hcont
      exact hcont
    exact ht.eventually hJgerm

end DifferentialGeometry.Geometry.Riemannian.Exponential
