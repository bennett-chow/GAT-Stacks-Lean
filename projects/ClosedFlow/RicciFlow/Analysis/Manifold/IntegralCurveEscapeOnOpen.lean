/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Extension

/-! # Forward escape of integral curves of a vector field that is `C¹` on an open set

The maximal-curve theory of TauCeti (`maximalIntegralCurve`) needs a vector field that is `C¹` on
the whole manifold. Here `v` is only `C¹` on an open set `U`, and we build the forward maximal
integral curve of `v` inside `U` directly.

* `isMIntegralCurveOn_Ioo_eqOn_of_mapsTo`: two integral curves on an open interval agreeing at one
  time agree on the interval, provided one of them stays in `U`. (Mathlib's
  `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`, which uses the field only along the curve.)
* `exists_isMIntegralCurveOn_Ico_escape`: for `x₀ ∈ U` and `T > 0` there are `t₀ ∈ (0, T]` and an
  integral curve `γ` of `v` on `[0, t₀)` from `x₀`, staying in `U`, which, if `t₀ < T`, has no
  cluster point in `U` as `t → t₀⁻`.

*Proof of the escape lemma.* Let `S` be the set of times `s > 0` carrying an integral curve of `v`
in `U` through `x₀` on some `(a, s)`, `a < 0`; it is nonempty (local existence) and downward
closed, and any two such curves agree on their common interval. Put `t₀ = sup (S ∩ (-∞, T])` and
glue the witnesses into one curve `Γ` on `[0, t₀)`. If `t₀ < T` and `b ∈ U` were a cluster point,
the uniform local existence time near `b` (`exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo`)
would extend `Γ` past `t₀`; its value at `t₀` is `b ∈ U`, so it stays in `U` a little longer, and
a time beyond `t₀` lies in `S ∩ (-∞, T]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {U : Set M}

/-- **Uniqueness of integral curves on an open interval, for a field `C¹` on an open set.** Two
integral curves of `v` on `(a, b)` agreeing at one time agree on `(a, b)`, provided the first
stays in a set `U` on which `v` is `C¹`. -/
theorem isMIntegralCurveOn_Ioo_eqOn_of_mapsTo [IsManifold I 1 M] [BoundarylessManifold I M]
    [T2Space M] {γ γ' : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hv : ∀ y ∈ U, ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) y)
    (hγU : MapsTo γ (Ioo a b) U)
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hγ' : IsMIntegralCurveOn γ' v (Ioo a b))
    (h : γ t₀ = γ' t₀) : EqOn γ γ' (Ioo a b) := by
  set s := {t | γ t = γ' t} ∩ Ioo a b with hs
  suffices hsub : Ioo a b ⊆ s from fun t ht ↦ mem_ofPred.mp ((subset_def ▸ hsub) t ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := s) _
    ⟨t₀, ⟨ht₀, ⟨h, ht₀⟩⟩⟩
  · rw [hs, inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      rw [Subtype.coe_mk]
      exact hγ.continuousWithinAt ht |>.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      rw [Subtype.coe_mk]
      exact hγ'.continuousWithinAt ht |>.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  · rw [isOpen_iff_mem_nhds]
    intro t₁ ht₁
    have hmem := Ioo_mem_nhds ht₁.2.1 ht₁.2.2
    have heq : γ =ᶠ[𝓝 t₁] γ' := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hv _ (hγU ht₁.2)) (hγ.isMIntegralCurveAt hmem) (hγ'.isMIntegralCurveAt hmem) ht₁.1
    apply (heq.and hmem).mono
    exact fun _ ht ↦ ht

/-- **Forward escape lemma for a vector field `C¹` on an open set.** Let `v` be `C¹` on an open
set `U ∋ x₀` of a Hausdorff boundaryless `C¹` manifold, and `T > 0`. There are `t₀ ∈ (0, T]` and
an integral curve `γ` of `v` on `[0, t₀)` with `γ 0 = x₀`, staying in `U`, which, if `t₀ < T`, has
no cluster point in `U` as `t → t₀⁻`. -/
theorem exists_isMIntegralCurveOn_Ico_escape [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] [T2Space M] (hU : IsOpen U)
    (hv : ∀ y ∈ U, ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) y)
    {x₀ : M} (hx₀ : x₀ ∈ U) {T : ℝ} (hT : 0 < T) :
    ∃ t₀ ∈ Ioc 0 T, ∃ γ : ℝ → M, γ 0 = x₀ ∧ IsMIntegralCurveOn γ v (Ico 0 t₀) ∧
      MapsTo γ (Ico 0 t₀) U ∧ (t₀ < T → ∀ b ∈ U, ¬ MapClusterPt b (𝓝[<] t₀) γ) := by
  classical
  have : Nonempty M := ⟨x₀⟩
  -- the times carrying a witness curve
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ s, s ∈ S ↔ (0 < s ∧ ∃ γ : ℝ → M, ∃ a < (0 : ℝ),
      γ 0 = x₀ ∧ IsMIntegralCurveOn γ v (Ioo a s) ∧ MapsTo γ (Ioo a s) U) :=
    ⟨{s | 0 < s ∧ ∃ γ : ℝ → M, ∃ a < (0 : ℝ),
      γ 0 = x₀ ∧ IsMIntegralCurveOn γ v (Ioo a s) ∧ MapsTo γ (Ioo a s) U}, fun _ ↦ Iff.rfl⟩
  have hSpos : ∀ s ∈ S, 0 < s := fun s hs ↦ ((hS s).1 hs).1
  have hex : ∀ s ∈ S, ∃ γ : ℝ → M, ∃ a < (0 : ℝ),
      γ 0 = x₀ ∧ IsMIntegralCurveOn γ v (Ioo a s) ∧ MapsTo γ (Ioo a s) U :=
    fun s hs ↦ ((hS s).1 hs).2
  choose! Γs A hA hΓ0 hΓ hΓU using hex
  -- a witness agrees with any integral curve through `x₀` on the common interval
  have hagree : ∀ s ∈ S, ∀ (δ : ℝ → M) (p q : ℝ), p < 0 → 0 < q → δ 0 = x₀ →
      IsMIntegralCurveOn δ v (Ioo p q) → EqOn (Γs s) δ (Ioo (max (A s) p) (min s q)) := by
    intro s hs δ p q hp hq hδ0 hδ
    have hsub₁ : Ioo (max (A s) p) (min s q) ⊆ Ioo (A s) s :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hsub₂ : Ioo (max (A s) p) (min s q) ⊆ Ioo p q :=
      Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    exact isMIntegralCurveOn_Ioo_eqOn_of_mapsTo (t₀ := 0)
      ⟨max_lt (hA s hs) hp, lt_min (hSpos s hs) hq⟩ hv ((hΓU s hs).mono_left hsub₁)
      ((hΓ s hs).mono hsub₁) (hδ.mono hsub₂) ((hΓ0 s hs).trans hδ0.symm)
  -- `S` is downward closed
  have hdown : ∀ s ∈ S, ∀ s', 0 < s' → s' ≤ s → s' ∈ S := fun s hs s' hs' hle ↦
    (hS s').2 ⟨hs', Γs s, A s, hA s hs, hΓ0 s hs, (hΓ s hs).mono (Ioo_subset_Ioo_right hle),
      (hΓU s hs).mono_left (Ioo_subset_Ioo_right hle)⟩
  -- `S` is nonempty: local existence
  obtain ⟨r, hr, hrS⟩ : ∃ r, 0 < r ∧ r ∈ S := by
    obtain ⟨w, hw, ε, hε, hloc⟩ := exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo (hv x₀ hx₀)
    obtain ⟨γ₁, hγ₁0, hγ₁⟩ := hloc 0 x₀ (mem_of_mem_nhds hw)
    have hcont : ContinuousAt γ₁ 0 :=
      (hγ₁.isMIntegralCurveAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousAt
    have hpre : γ₁ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (hU.mem_nhds (by rw [hγ₁0]; exact hx₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hδε : 0 < min δ ε := lt_min hδ hε
    refine ⟨min δ ε, hδε, (hS _).2 ⟨hδε, γ₁, -min δ ε, by linarith, hγ₁0, ?_, ?_⟩⟩
    · exact hγ₁.mono (Ioo_subset_Ioo (by linarith [min_le_right δ ε])
        (by linarith [min_le_right δ ε]))
    · intro t ht
      have hmemb : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [ht.1, ht.2, min_le_left δ ε]
      exact hball hmemb
  -- the stopping time `t₀ = sup (S ∩ (-∞, T])`
  have hne : (S ∩ Iic T).Nonempty :=
    ⟨min r T, hdown r hrS _ (lt_min hr hT) (min_le_left _ _), mem_Iic.mpr (min_le_right _ _)⟩
  have hbdd : BddAbove (S ∩ Iic T) := ⟨T, fun _ hs ↦ mem_Iic.mp hs.2⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, IsLUB (S ∩ Iic T) t₀ := ⟨_, isLUB_csSup hne hbdd⟩
  have ht₀T : t₀ ≤ T := ht₀.2 fun _ hs ↦ mem_Iic.mp hs.2
  have ht₀pos : 0 < t₀ := lt_of_lt_of_le (lt_min hr hT)
    (ht₀.1 ⟨hdown r hrS _ (lt_min hr hT) (min_le_left _ _), mem_Iic.mpr (min_le_right _ _)⟩)
  have hlt : ∀ s, 0 < s → s < t₀ → s ∈ S := by
    intro s hs hst
    obtain ⟨s', hs', hss', -⟩ := ht₀.exists_between hst
    exact hdown s' hs'.1 s hs hss'.le
  -- the glued curve
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ → M, ∀ t, Γ t = Γs ((t + t₀) / 2) t := ⟨_, fun _ ↦ rfl⟩
  have hmid : ∀ t ∈ Ico 0 t₀, (t + t₀) / 2 ∈ S := fun t ht ↦
    hlt _ (by linarith [ht.1]) (by linarith [ht.2])
  have hΓeq : ∀ s ∈ S, ∀ t ∈ Ico 0 t₀, t < s → Γ t = Γs s t := by
    intro s hs t ht hts
    have hm := hmid t ht
    rw [hΓdef]
    exact hagree _ hm (Γs s) (A s) s (hA s hs) (hSpos s hs) (hΓ0 s hs) (hΓ s hs)
      ⟨lt_of_lt_of_le (max_lt (hA _ hm) (hA s hs)) ht.1, lt_min (by linarith [ht.2]) hts⟩
  have hΓ0' : Γ 0 = x₀ := by
    rw [hΓdef]
    exact hΓ0 _ (hmid 0 ⟨le_rfl, ht₀pos⟩)
  have hΓmaps : MapsTo Γ (Ico 0 t₀) U := by
    intro t ht
    have hm := hmid t ht
    rw [hΓdef]
    exact hΓU _ hm ⟨lt_of_lt_of_le (hA _ hm) ht.1, by linarith [ht.2]⟩
  have hΓint : IsMIntegralCurveOn Γ v (Ico 0 t₀) := by
    intro t ht
    have hm := hmid t ht
    have hts : t < (t + t₀) / 2 := by linarith [ht.2]
    have hon : IsMIntegralCurveOn Γ v (Ico 0 ((t + t₀) / 2)) := by
      refine IsMIntegralCurveOn.congr ((hΓ _ hm).mono ?_) ?_
      · exact Ico_subset_Ioo_left (hA _ hm)
      · intro t' ht'
        exact hΓeq _ hm t' ⟨ht'.1, by linarith [ht'.2]⟩ ht'.2
    refine (hon t ⟨ht.1, hts⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio ((t + t₀) / 2), isOpen_Iio, hts, fun y hy ↦ ⟨hy.2.1, hy.1⟩⟩
  refine ⟨t₀, ⟨ht₀pos, ht₀T⟩, Γ, hΓ0', hΓint, hΓmaps, ?_⟩
  -- escape: a cluster point in `U` would extend the curve past `t₀`
  intro ht₀T' b hbU hb
  obtain ⟨w, hw, ε, hε, hloc⟩ := exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo (hv b hbU)
  have hmem : Ioo (max 0 (t₀ - ε / 2)) t₀ ∈ 𝓝[<] t₀ :=
    Ioo_mem_nhdsLT (max_lt ht₀pos (by linarith))
  obtain ⟨t₁, ht₁w, ht₁⟩ := ((mapClusterPt_iff_frequently.mp hb w hw).and_eventually hmem).exists
  have ht₁0 : 0 < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁.1
  have ht₁ε : t₀ - ε / 2 < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁.1
  have ht₁t₀ : t₁ < t₀ := ht₁.2
  -- the witness `γL` up to `(t₁ + t₀) / 2` and the local solution `β` through `Γ t₁`
  have hs₁ : (t₁ + t₀) / 2 ∈ S := hlt _ (by linarith) (by linarith)
  obtain ⟨β, hβ0, hβ⟩ := hloc t₁ (Γ t₁) ht₁w
  obtain ⟨γL, aL, haL0, hγL0, hγL, hγLU, hΓt₁⟩ : ∃ γL : ℝ → M, ∃ aL : ℝ, aL < 0 ∧ γL 0 = x₀ ∧
      IsMIntegralCurveOn γL v (Ioo aL ((t₁ + t₀) / 2)) ∧
      MapsTo γL (Ioo aL ((t₁ + t₀) / 2)) U ∧ Γ t₁ = γL t₁ :=
    ⟨_, _, hA _ hs₁, hΓ0 _ hs₁, hΓ _ hs₁, hΓU _ hs₁,
      hΓeq _ hs₁ t₁ ⟨ht₁0.le, ht₁t₀⟩ (by linarith)⟩
  -- `γL = β` on `(p, q) ∋ t₁`
  obtain ⟨p, hpL, hpε, hpt₁⟩ : ∃ p, aL ≤ p ∧ t₁ - ε ≤ p ∧ p < t₁ :=
    ⟨max aL (t₁ - ε), le_max_left _ _, le_max_right _ _, max_lt (by linarith) (by linarith)⟩
  obtain ⟨q, hqL, hqε, ht₁q⟩ : ∃ q, q ≤ (t₁ + t₀) / 2 ∧ q ≤ t₁ + ε ∧ t₁ < q :=
    ⟨min ((t₁ + t₀) / 2) (t₁ + ε), min_le_left _ _, min_le_right _ _,
      lt_min (by linarith) (by linarith)⟩
  have hpq₁ : Ioo p q ⊆ Ioo aL ((t₁ + t₀) / 2) := Ioo_subset_Ioo hpL hqL
  have hpq₂ : Ioo p q ⊆ Ioo (t₁ - ε) (t₁ + ε) := Ioo_subset_Ioo hpε hqε
  have hLβ : EqOn γL β (Ioo p q) :=
    isMIntegralCurveOn_Ioo_eqOn_of_mapsTo ⟨hpt₁, ht₁q⟩ hv (hγLU.mono_left hpq₁)
      (hγL.mono hpq₁) (hβ.mono hpq₂) (by rw [hβ0]; exact hΓt₁.symm)
  -- the extension `Δ`: `γL` up to `t₁`, then `β`
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ → M, ∀ t, Δ t = if t ≤ t₁ then γL t else β t :=
    ⟨_, fun _ ↦ rfl⟩
  have hΔL : EqOn Δ γL (Ioo aL q) := by
    intro t ht
    by_cases h : t ≤ t₁
    · rw [hΔdef, ite_eq_left h]
    · rw [hΔdef, ite_eq_right h]
      exact (hLβ ⟨lt_of_lt_of_le hpt₁ (le_of_not_ge h), ht.2⟩).symm
  have hΔβ : EqOn Δ β (Ioo p (t₁ + ε)) := by
    intro t ht
    by_cases h : t ≤ t₁
    · rw [hΔdef, ite_eq_left h]
      exact hLβ ⟨ht.1, lt_of_le_of_lt h ht₁q⟩
    · rw [hΔdef, ite_eq_right h]
  have hΔ : IsMIntegralCurveOn Δ v (Ioo aL (t₁ + ε)) := by
    apply IsMIntegralCurveAt.isMIntegralCurveOn
    intro t ht
    by_cases htq : t < q
    · refine IsMIntegralCurveOn.isMIntegralCurveAt (s := Ioo aL q) ?_ (Ioo_mem_nhds ht.1 htq)
      exact IsMIntegralCurveOn.congr (hγL.mono (Ioo_subset_Ioo_right hqL)) hΔL
    · have hpt : p < t := lt_of_lt_of_le (lt_trans hpt₁ ht₁q) (not_lt.mp htq)
      refine IsMIntegralCurveOn.isMIntegralCurveAt (s := Ioo p (t₁ + ε)) ?_
        (Ioo_mem_nhds hpt ht.2)
      exact IsMIntegralCurveOn.congr (hβ.mono (Ioo_subset_Ioo_left hpε)) hΔβ
  have hΔ0 : Δ 0 = x₀ := by
    rw [hΔdef, ite_eq_left ht₁0.le, hγL0]
  have hεt₀ : t₀ < t₁ + ε := by linarith [ht₁ε]
  -- `Δ = Γ` on `[0, t₀)`
  have hΔΓ : EqOn Δ Γ (Ico 0 t₀) := by
    intro t ht
    have hm := hmid t ht
    rw [hΓdef]
    exact (hagree _ hm Δ aL (t₁ + ε) haL0 (by linarith) hΔ0 hΔ
      ⟨lt_of_lt_of_le (max_lt (hA _ hm) haL0) ht.1,
        lt_min (by linarith [ht.2]) (by linarith [ht.2, hεt₀])⟩).symm
  -- `Δ` stays in `U` on `(aL, t₀)`
  have hΔU : MapsTo Δ (Ioo aL t₀) U := by
    intro t ht
    by_cases ht0 : t < 0
    · rw [hΔdef, ite_eq_left (by linarith)]
      exact hγLU ⟨ht.1, by linarith⟩
    · rw [hΔΓ ⟨not_lt.mp ht0, ht.2⟩]
      exact hΓmaps ⟨not_lt.mp ht0, ht.2⟩
  -- `Δ t₀ = b`
  have hΔcont : ContinuousAt Δ t₀ :=
    (hΔ.isMIntegralCurveAt (Ioo_mem_nhds (by linarith) hεt₀)).continuousAt
  have htend : Tendsto Γ (𝓝[<] t₀) (𝓝 (Δ t₀)) := by
    refine (hΔcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
    exact hΔΓ ⟨ht.1.le, ht.2⟩
  have hbΔ : b = Δ t₀ :=
    eq_of_nhds_neBot (ClusterPt.mono (show ClusterPt b (map Γ (𝓝[<] t₀)) from hb) htend)
  -- `Δ` stays in `U` a little past `t₀`: a time of `S ∩ (-∞, T]` beyond `t₀`
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hΔcont.preimage_mem_nhds (hU.mem_nhds (by rw [← hbΔ]; exact hbU)))
  obtain ⟨s', hs't₀, hs'T, hs'ε, hs'δ⟩ :
      ∃ s', t₀ < s' ∧ s' ≤ T ∧ s' ≤ t₁ + ε ∧ s' ≤ t₀ + δ / 2 :=
    ⟨min (t₀ + δ / 2) (min T (t₁ + ε)), lt_min (by linarith) (lt_min ht₀T' hεt₀),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      min_le_left _ _⟩
  have hs'S : s' ∈ S := by
    refine (hS s').2 ⟨by linarith, Δ, aL, haL0, hΔ0, hΔ.mono (Ioo_subset_Ioo_right hs'ε), ?_⟩
    intro t ht
    by_cases htt₀ : t < t₀
    · exact hΔU ⟨ht.1, htt₀⟩
    · have hmemb : t ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.2, not_lt.mp htt₀, hs'δ]
      exact hball hmemb
  exact absurd (ht₀.1 ⟨hs'S, mem_Iic.mpr hs'T⟩) (not_le.mpr hs't₀)

end RicciFlow.Analysis.Manifold
