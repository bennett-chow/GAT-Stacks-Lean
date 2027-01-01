/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeAtlas

/-! # Smoothness of C¹ coframe-affine diffeomorphisms

The actual full differential equation upgrades a C¹ diffeomorphism preserving
a smooth coframe up to one constant linear map. This is the regularity bridge
for original deck transformations after the coframe realization changes atlas.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M]

private def chartC1 (c : PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞) :
    PartialDiffeomorph I 𝓘(ℝ, Q) M Q 1 :=
  { c with contMDiffOn_toFun := c.contMDiffOn.of_le (by simp)
           contMDiffOn_invFun := c.symm.contMDiffOn.of_le (by simp) }

private theorem smooth_coordinates
    (c d : PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (hinverse : ∀ z ∈ d.target, (theta z).IsInvertible)
    (hc : ∀ x ∈ c.source,
      (theta (c x)).comp (mfderiv I 𝓘(ℝ, Q) c x) = omega x)
    (hd : ∀ x ∈ d.source,
      (theta (d x)).comp (mfderiv I 𝓘(ℝ, Q) d x) = omega x)
    (Φ : Diffeomorph I I M M 1) (A : E →L[ℝ] E)
    (hΦ : ∀ x, (omega (Φ x)).comp (mfderiv I I Φ x) = A.comp (omega x)) :
    let T := ((chartC1 c).symm.trans Φ.toPartialDiffeomorph).trans (chartC1 d)
    ContDiffOn ℝ ∞ T T.source := by
  intro T
  have hT : ContDiffOn ℝ 1 T T.source := contMDiffOn_iff_contDiffOn.mp T.contMDiffOn
  apply contDiffOn_of_pullback_eq T.open_source d.open_target theta htheta.contDiffOn
    hinverse (fun x => A.comp (theta x))
    (contDiff_const.clm_comp htheta).contDiffOn hT.differentiableOn_one
    (fun x hx => d.toPartialEquiv.map_source hx.2)
  intro x hx
  have hxc : x ∈ c.target := hx.1.1
  have hyc : c.symm x ∈ c.source := c.toPartialEquiv.map_target hxc
  have hyd : Φ (c.symm x) ∈ d.source := hx.2
  have hc' := (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hyc)).mdifferentiableAt
    (by simp)
  have hd' := (d.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hyd)).mdifferentiableAt
    (by simp)
  have hci := (c.symm.contMDiffOn.contMDiffAt
    (c.open_target.mem_nhds hxc)).mdifferentiableAt (by simp)
  have hΦ' := Φ.contMDiff.mdifferentiableAt (x := c.symm x) (by simp)
  have hchain : fderiv ℝ T x =
      ((mfderiv I 𝓘(ℝ, Q) d (Φ (c.symm x))).comp (mfderiv I I Φ (c.symm x))).comp
        (mfderiv 𝓘(ℝ, Q) I c.symm x) := by
    have h := mfderiv_comp x (hd'.comp (c.symm x) hΦ') hci
    rw [mfderiv_comp (c.symm x) hd' hΦ'] at h
    simpa only [mfderiv_eq_fderiv] using! h
  have he : (c ∘ c.symm : Q → Q) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_target.mem_nhds hxc] with z hz
    exact c.toPartialEquiv.right_inv hz
  have hcancel : (mfderiv I 𝓘(ℝ, Q) c (c.symm x)).comp
      (mfderiv 𝓘(ℝ, Q) I c.symm x) = ContinuousLinearMap.id ℝ Q := by
    have h := mfderiv_comp x hc' hci
    rw [mfderiv_eq_fderiv] at h
    exact h.symm.trans (he.fderiv_eq.trans fderiv_id)
  change (theta (d (Φ (c.symm x)))).comp (fderiv ℝ T x) = A.comp (theta x)
  rw [hchain, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    hd _ hyd, hΦ, ContinuousLinearMap.comp_assoc, ← hc _ hyc,
    ContinuousLinearMap.comp_assoc, hcancel, ContinuousLinearMap.comp_id]
  exact congrArg (fun z => A.comp (theta z)) (c.toPartialEquiv.right_inv hxc)

/-- An actual C¹ diffeomorphism transporting the smooth coframe by a constant
linear map is smooth. No smoothness of that diffeomorphism is assumed. -/
theorem contMDiff_diffeomorph_of_coframe_pullback {ι : Type*}
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (hinverse : ∀ i, ∀ z ∈ (c i).target, (theta z).IsInvertible)
    (hc : ∀ i, ∀ x ∈ (c i).source,
      (theta (c i x)).comp (mfderiv I 𝓘(ℝ, Q) (c i) x) = omega x)
    (Φ : Diffeomorph I I M M 1) (A : E →L[ℝ] E)
    (hΦ : ∀ x, (omega (Φ x)).comp (mfderiv I I Φ x) = A.comp (omega x)) :
    ContMDiff I I ∞ Φ := by
  intro p
  obtain ⟨i, hi⟩ := hcover p
  obtain ⟨j, hj⟩ := hcover (Φ p)
  let T := ((chartC1 (c i)).symm.trans Φ.toPartialDiffeomorph).trans (chartC1 (c j))
  have hip : (c i).symm (c i p) = p := (c i).toPartialEquiv.left_inv hi
  have hsrc : c i p ∈ T.source := by
    change ((c i p ∈ (c i).target ∧ (c i).symm (c i p) ∈ (univ : Set M)) ∧
      Φ ((c i).symm (c i p)) ∈ (c j).source)
    rw [hip]
    exact ⟨⟨(c i).toPartialEquiv.map_source hi, mem_univ _⟩, hj⟩
  have hT := smooth_coordinates (c i) (c j) theta htheta omega (hinverse j)
    (hc i) (hc j) Φ A hΦ
  have hTc : ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, Q) ∞ T (c i p) :=
    (hT.contDiffAt (T.open_source.mem_nhds hsrc)).contMDiffAt
  have htarget : T (c i p) ∈ (c j).target := by
    change c j (Φ ((c i).symm (c i p))) ∈ (c j).target
    rw [hip]
    exact (c j).toPartialEquiv.map_source hj
  have hlocal := ((c j).symm.contMDiffOn.contMDiffAt
    ((c j).open_target.mem_nhds htarget)).comp p
      (hTc.comp p ((c i).contMDiffOn.contMDiffAt ((c i).open_source.mem_nhds hi)))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(c i).open_source.mem_nhds hi,
    Φ.continuous.continuousAt.preimage_mem_nhds ((c j).open_source.mem_nhds hj)] with x hx hΦx
  change Φ x = (c j).symm (c j (Φ ((c i).symm (c i x))))
  have hix : (c i).symm (c i x) = x := (c i).toPartialEquiv.left_inv hx
  have hjx : (c j).symm (c j (Φ x)) = Φ x := (c j).toPartialEquiv.left_inv hΦx
  rw [hix, hjx]

end LocalCoframe
