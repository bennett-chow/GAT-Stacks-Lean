import Continuation.SignatureJointPhase.Logarithm
import Continuation.SignatureJointDensity.Exponential

/-! The actual logarithmic phase on a common original exponential product chart. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On any common original exponential product chart, its tangent-frame source is a
normal domain, its genuine logarithm is its actual inverse, and the resulting phase is jointly
smooth. All conclusions use the same chart, original metric and tangent frame. -/
theorem normalPhase_of_expMap_product_chart (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (χ : OpenPartialHomeomorph (M × E) (M × M))
    {S : Set M} {U : Set E} (hs : χ.source = S ×ˢ U) (hSe : S ⊆ e.baseSet)
    (hzero : (0 : E) ∈ U) (hstar : StarConvex ℝ 0 U)
    (hf : ∀ z ∈ χ.source, χ z = (z.1, expMap g z.1 (e.symmL ℝ z.1 z.2)))
    (hχ : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source)
    (hi : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target)
    (hd : ∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x ∈ S, IsNormalDomain I M x ((e.symmL ℝ x) '' U)) ∧
    (∀ q ∈ χ.target, riemannianLog I M q.1 ((e.symmL ℝ q.1) '' U) q.2 =
      e.symmL ℝ q.1 (χ.symm q).2) ∧
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase q.1 ((e.symmL ℝ q.1) '' U) q.2) χ.target := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  have hb : ∀ z ∈ χ.source, (χ z).1 = z.1 := fun z hz => congrArg Prod.fst (hf z hz)
  have hbase (q : M × M) (hq : q ∈ χ.target) : (χ.symm q).1 = q.1 := by
    have h := hb (χ.symm q) (χ.map_target hq)
    rw [χ.right_inv hq] at h
    exact h.symm
  have hqS (q : M × M) (hq : q ∈ χ.target) : q.1 ∈ S := by
    have h := (hs ▸ χ.map_target hq).1
    rwa [hbase q hq] at h
  have hnorm (x : M) (hx : x ∈ S) :
      IsNormalDomain I M x ((e.symmL ℝ x) '' U) := by
    let ψ := χ.slice hb x
    let L := (e.continuousLinearEquivAt ℝ x (hSe hx)).symm
    have hL (v : E) : L v = e.symmL ℝ x v :=
      congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) (hSe hx)) v
    have hsource : ψ.source = U := by
      ext v
      change (x, v) ∈ χ.source ↔ v ∈ U
      simp only [hs, mem_prod, hx, true_and]
    have hn := isNormalDomain_image_of_exponential_chart x ψ L
      (hsource.symm ▸ hzero) (hsource.symm ▸ hstar)
      (χ.contMDiffOn_slice hb hχ x) (χ.contMDiffOn_slice_symm hb hi x)
      (fun v hv => by
        rw [hL, ← expDomain_eq_native g x]
        exact hd (x, v) hv)
      (fun v hv => by
        change (χ (x, v)).2 = riemannianExp I M x (L v)
        rw [hf (x, v) hv, hL, expMap_eq_riemannianExp])
    simpa only [hsource, show (L : E → TangentSpace I x) = e.symmL ℝ x from funext hL]
      using hn
  have hlog (q : M × M) (hq : q ∈ χ.target) :
      riemannianLog I M q.1 ((e.symmL ℝ q.1) '' U) q.2 = e.symmL ℝ q.1 (χ.symm q).2 := by
    let ψ := χ.slice hb q.1
    let L := (e.continuousLinearEquivAt ℝ q.1 (hSe (hqS q hq))).symm
    have hL (v : E) : L v = e.symmL ℝ q.1 v :=
      congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) (hSe (hqS q hq))) v
    have h := riemannianLog_eq_exponential_chart_inverse (hnorm q.1 (hqS q hq)) ψ L
      (fun v hv => ⟨v, (hs ▸ (show (q.1, v) ∈ χ.source from hv)).2, (hL v).symm⟩)
      (fun v hv => by
        change (χ (q.1, v)).2 = riemannianExp I M q.1 (L v)
        rw [hf (q.1, v) hv, hL, expMap_eq_riemannianExp]) hq
    exact h.trans (hL _)
  have hvec : ContMDiffOn (I.prod I) I.tangent ∞
      (fun q : M × M => (⟨q.1, e.symmL ℝ q.1 (χ.symm q).2⟩ : TangentBundle I M))
      χ.target := by
    have hmap : MapsTo (fun q : M × M => (q.1, (χ.symm q).2)) χ.target e.target :=
      fun q hq => e.mem_target.mpr (hSe (hqS q hq))
    have hcoord := contMDiffOn_fst.prodMk (contMDiff_snd.comp_contMDiffOn hi)
    apply (e.contMDiffOn_symm.comp hcoord hmap).congr
    intro q hq
    change (⟨q.1, e.symmL ℝ q.1 (χ.symm q).2⟩ : TangentBundle I M) =
      e.toOpenPartialHomeomorph.symm (q.1, (χ.symm q).2)
    rw [← e.mk_symm (hSe (hqS q hq)), ← e.symmL_apply (R := ℝ) (hSe (hqS q hq))]
  have hinner := ContMDiffOn.inner_bundle (IB := I) (F := E)
    (E := fun x : M => TangentSpace I x) hvec hvec
  refine ⟨hnorm, hlog, ((contMDiffOn_const (c := (1 / 2 : ℝ))).mul hinner).congr ?_⟩
  intro q hq
  simp only [normalPhase, hlog q hq, Pi.mul_apply, real_inner_self_eq_norm_sq]

end DifferentialGeometry.Geometry.Riemannian.Exponential
