/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.CoframeAtlas
import DifferentialGeometry.Geometry.Connection.ParallelTransport.HorizontalLift
import Mathlib.Topology.Connected.Clopen

/-! # Parallel frames preserve the coframe reduction

The actual along-curve covariant derivative and its uniqueness theorem identify
horizontal frames with the atlas's parallel frames on every chart interval.
Connectedness propagates subgroup membership along the entire curve.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace FiberBundle.SmoothCoframeAtlas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι)

/-- On an interval lying in one atlas chart, an actual horizontal frame is the
local parallel coframe followed by its fixed initial orthogonal transformation. -/
theorem horizontalFrame_eq_coframe_on_interval (hA : A.HasLocallyConstantTransitions)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J) (i : ι)
    (hi : ∀ t ∈ J, γ t ∈ A.domain i)
    (p : ∀ t, V (γ t) ≃ₗᵢ[ℝ] F) (hp : A.covariantDerivative.IsHorizontalFrameOn γ J p)
    {t : ℝ} (ht : t ∈ J) :
    p t = (A.coframe i (γ t)).trans ((A.coframe i (γ t₀)).symm.trans (p t₀)) := by
  apply LinearIsometryEquiv.symm_bijective.injective
  ext v
  let c := A.coframe i (γ t₀) ((p t₀).symm v)
  have hσ (s : ℝ) (hs : s ∈ J) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun x => (⟨x, (A.coframe i x).symm c⟩ : TotalSpace F V)) (γ s) :=
    ((A.smooth i c).contMDiffAt ((A.isOpen_domain i).mem_nhds (hi s hs))).mdifferentiableAt
      (by simp)
  have hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, (A.coframe i (γ s)).symm c⟩ : TotalSpace F V)) J :=
    fun s hs => (hσ s hs).comp_mdifferentiableWithinAt s
      ((hγ s hs).mdifferentiableWithinAt (by simp))
  have hpar : ∀ s ∈ J, A.covariantDerivative.derivAlongWithin γ
      (fun u => (A.coframe i (γ u)).symm c) J s = 0 := by
    intro s hs
    rw [A.covariantDerivative.derivAlongWithin_section
      ((hγ s hs).mdifferentiableWithinAt (by simp)) (hσ s hs),
      A.covariantDerivative_frame_eq_zero hA i c (hi s hs), zero_apply]
  exact A.covariantDerivative.parallel_section_eq_on_interval
    (A.contMDiffCovariantDerivative hA) hJ ht₀ hγ (hp v).1 hW (hp v).2 hpar
    (by simp [c]) t ht

/-- The relative orthogonal transformation of a horizontal frame and a local
parallel coframe is locally constant along an interval, including its endpoints. -/
theorem eventuallyEq_horizontalFrame_comparison (hA : A.HasLocallyConstantTransitions)
    {γ : ℝ → M} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (p : ∀ t, V (γ t) ≃ₗᵢ[ℝ] F) (hp : A.covariantDerivative.IsHorizontalFrameOn γ J p)
    (i : ι) {t : ℝ} (ht : t ∈ J) (hi : γ t ∈ A.domain i) :
    ∀ᶠ s in 𝓝[J] t, γ s ∈ A.domain i ∧
      (A.coframe i (γ s)).symm.trans (p s) =
        (A.coframe i (γ t)).symm.trans (p t) := by
  have hn : γ ⁻¹' A.domain i ∈ 𝓝[J] t :=
    (hγ.continuousOn t ht).preimage_mem_nhdsWithin ((A.isOpen_domain i).mem_nhds hi)
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let L := Ioo a b ∩ J
  have hL : L.OrdConnected := ordConnected_Ioo.inter hJ
  have htL : t ∈ L := ⟨hab, ht⟩
  have hLi : ∀ s ∈ L, γ s ∈ A.domain i := fun s hs => hsub ⟨hI hs.1, hs.2⟩
  have hpL : A.covariantDerivative.IsHorizontalFrameOn γ L p := by
    intro v
    refine ⟨(hp v).1.mono inter_subset_right, ?_⟩
    intro s hs
    exact A.covariantDerivative.derivAlongWithin_eq_zero_mono
      ((hp v).1 s hs.2) inter_subset_right ((hp v).2 s hs.2)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hab.1 hab.2), self_mem_nhdsWithin]
    with s hs hsJ
  have he := A.horizontalFrame_eq_coframe_on_interval hA hL htL
    (hγ.mono inter_subset_right) i hLi p hpL (show s ∈ L from ⟨hs, hsJ⟩)
  refine ⟨hLi s ⟨hs, hsJ⟩, ?_⟩
  rw [he]
  ext v
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

/-- A horizontal coframe initially in the subgroup reduction stays in it along
any interval. This is proved from the actual parallel equation, not assumed as
an invariant-set or holonomy hypothesis. -/
theorem horizontalFrame_transition_mem (hA : A.HasLocallyConstantTransitions)
    (K : Subgroup (F ≃ₗᵢ[ℝ] F))
    (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
      (A.coframe i x).symm.trans (A.coframe j x) ∈ K)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (p : ∀ t, V (γ t) ≃ₗᵢ[ℝ] F) (hp : A.covariantDerivative.IsHorizontalFrameOn γ J p)
    (i₀ : ι) (hi₀ : γ t₀ ∈ A.domain i₀)
    (h₀ : (A.coframe i₀ (γ t₀)).symm.trans (p t₀) ∈ K)
    {t : ℝ} (ht : t ∈ J) (i : ι) (hi : γ t ∈ A.domain i) :
    (A.coframe i (γ t)).symm.trans (p t) ∈ K := by
  let P (s : ℝ) : Prop := ∃ j, γ s ∈ A.domain j ∧
    (A.coframe j (γ s)).symm.trans (p s) ∈ K
  have hPi (s : ℝ) (j : ι) (hj : γ s ∈ A.domain j) :
      P s ↔ (A.coframe j (γ s)).symm.trans (p s) ∈ K := by
    refine ⟨?_, fun h => ⟨j, hj, h⟩⟩
    rintro ⟨k, hk, hkp⟩
    have he : (A.coframe j (γ s)).symm.trans (p s) =
        ((A.coframe k (γ s)).symm.trans (p s)) *
          ((A.coframe j (γ s)).symm.trans (A.coframe k (γ s))) := by
      ext v
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mul,
        Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [he]
    exact K.mul_mem hkp (hK j k (γ s) hj hk)
  have hlocal (s : ℝ) (hs : s ∈ J) : ∀ᶠ u in 𝓝[J] s, P s ↔ P u := by
    obtain ⟨j, hj⟩ := A.exists_mem (γ s)
    filter_upwards [A.eventuallyEq_horizontalFrame_comparison hA hJ hγ p hp j hs hj]
      with u hu
    rw [hPi s j hj, hPi u j hu.1, hu.2]
  have hprop : P t₀ ↔ P t := hJ.isPreconnected.induction₂
    (fun s u => P s ↔ P u) hlocal
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun _ _ _ _ h => h.symm) ht₀ ht
  exact (hPi t i hi).mp (hprop.mp ⟨i₀, hi₀, h₀⟩)

/-- The actual parallel transport, expressed in the starting and ending atlas
coframes, lies in the transition subgroup. For a loop and the same endpoint
chart this is precisely the usual holonomy containment statement. -/
theorem parallelTransport_transition_mem (hA : A.HasLocallyConstantTransitions)
    (K : Subgroup (F ≃ₗᵢ[ℝ] F))
    (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
      (A.coframe i x).symm.trans (A.coframe j x) ∈ K)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (T : ∀ t, V (γ t₀) ≃ₗᵢ[ℝ] V (γ t)) (hT₀ : ∀ v, T t₀ v = v)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) J)
    (hTpar : ∀ v t, t ∈ J →
      A.covariantDerivative.derivAlongWithin γ (fun s => T s v) J t = 0)
    (i₀ : ι) (hi₀ : γ t₀ ∈ A.domain i₀)
    {t : ℝ} (ht : t ∈ J) (i : ι) (hi : γ t ∈ A.domain i) :
    (A.coframe i₀ (γ t₀)).symm.trans ((T t).trans (A.coframe i (γ t))) ∈ K := by
  let p (s : ℝ) := (T s).symm.trans (A.coframe i₀ (γ t₀))
  have hp : A.covariantDerivative.IsHorizontalFrameOn γ J p :=
    fun v => ⟨hT ((A.coframe i₀ (γ t₀)).symm v),
      hTpar ((A.coframe i₀ (γ t₀)).symm v)⟩
  have he : T t₀ = LinearIsometryEquiv.refl ℝ (V (γ t₀)) :=
    LinearIsometryEquiv.ext hT₀
  have h₀ : (A.coframe i₀ (γ t₀)).symm.trans (p t₀) ∈ K := by
    have heq : (A.coframe i₀ (γ t₀)).symm.trans (p t₀) = 1 := by
      ext v
      simp only [p, he, LinearIsometryEquiv.trans_apply]
      exact (A.coframe i₀ (γ t₀)).apply_symm_apply v
    rw [heq]
    exact K.one_mem
  exact K.inv_mem (A.horizontalFrame_transition_mem hA K hK hJ ht₀ hγ p hp i₀ hi₀ h₀ ht i hi)

/-- For a finite transition subgroup, horizontal coframes through any reduced
coframe are constructed and remain in the reduction. Their actual inverse frame
sections depend smoothly on time and on the model vector. -/
theorem exists_horizontalFrame_in_reduction
    (K : Subgroup (F ≃ₗᵢ[ℝ] F)) (hKfinite : (K : Set (F ≃ₗᵢ[ℝ] F)).Finite)
    (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
      (A.coframe i x).symm.trans (A.coframe j x) ∈ K)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (p₀ : V (γ t₀) ≃ₗᵢ[ℝ] F) (i₀ : ι) (hi₀ : γ t₀ ∈ A.domain i₀)
    (h₀ : (A.coframe i₀ (γ t₀)).symm.trans p₀ ∈ K) :
    ∃ p : ∀ t, V (γ t) ≃ₗᵢ[ℝ] F,
      p t₀ = p₀ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : ℝ × F => (⟨γ z.1, (p z.1).symm z.2⟩ : TotalSpace F V)) (J ×ˢ univ) ∧
      A.covariantDerivative.IsHorizontalFrameOn γ J p ∧
      ∀ t ∈ J, ∀ i, γ t ∈ A.domain i →
        (A.coframe i (γ t)).symm.trans (p t) ∈ K := by
  have hA := A.hasLocallyConstantTransitions_of_finite K hKfinite hK
  obtain ⟨p, hp₀, hps, _, hph, _⟩ :=
    A.isMetricCompatible_covariantDerivative.exists_horizontal_frame_on_interval
      (A.contMDiffCovariantDerivative hA) hJ ht₀ hγ p₀
  refine ⟨p, hp₀, hps, hph, ?_⟩
  intro t ht i hi
  exact A.horizontalFrame_transition_mem hA K hK hJ ht₀ (hγ.of_le (by simp))
    p hph i₀ hi₀ (by rw [hp₀]; exact h₀) ht i hi

end FiberBundle.SmoothCoframeAtlas
