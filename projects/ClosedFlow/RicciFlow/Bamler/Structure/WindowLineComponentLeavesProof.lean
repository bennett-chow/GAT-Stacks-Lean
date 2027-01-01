/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowLineComponentChildren
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # Leaves (γ1b-1) and (γ1b-3): slice lines in the slice manifold and in open subsets

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(the translations of `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`). Proofs of the frozen
`OpenSubsetLipschitzLiftStatement` and `WindowSliceManifoldLineStatement`
(`WindowLineComponentChildren.lean`).

## Proof

* **Local to global for unit-speed curves** (`le_ofReal_abs_of_locally_le`): if a function `d₁`
  satisfying the triangle inequality is locally bounded by `d₂`, and a continuous curve is
  `1`-Lipschitz for `d₂`, it is `1`-Lipschitz for `d₁`: subdivide `[σ, σ']` below a Lebesgue
  number of the pulled-back cover and sum.
* (γ1b-3): `d_{g|_U} = d_g` locally (`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq`).
* (γ1b-1): the slice manifolds of each dimension embed openly in `(X_t, d_t)`
  (`isOpenEmbedding_toSlice`) and are disjoint (`dim_eq_of_toSpaceTime_eq`), so the set of
  parameters where the regular curve of `WindowLineData` lies in the `4`-dimensional part is
  clopen; it contains `0`. The lift is continuous (embedding), calibrated, and `1`-Lipschitz for
  `d_g` since `d_t = d_g` locally (`exists_mem_nhds_edist_toSlice_eq`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure
namespace WindowLineComponentLeavesProof

/-- Forward form of the local-to-global bound for unit-speed curves. -/
theorem le_ofReal_sub_of_locally_le {X : Type*} [TopologicalSpace X] (d₁ d₂ : X → X → ℝ≥0∞)
    (htri : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z)
    (hloc : ∀ p, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, d₁ x y ≤ d₂ x y)
    {γ : ℝ → X} (hγ : Continuous γ)
    (hlip : ∀ σ σ', d₂ (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'|)
    {σ σ' : ℝ} (hσ : σ ≤ σ') : d₁ (γ σ) (γ σ') ≤ ENNReal.ofReal (σ' - σ) := by
  choose V hV hVd using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc σ σ')
    (c := fun τ : ℝ => interior (γ ⁻¹' V (γ τ))) isCompact_Icc
    (fun _ => isOpen_interior) fun τ _ => mem_iUnion.2 ⟨τ, mem_interior_iff_mem_nhds.2
      (hγ.continuousAt.preimage_mem_nhds (hV (γ τ)))⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((σ' - σ) / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hσ) hδ.le) hN
  set h : ℝ := (σ' - σ) / N with hh
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hσ) hNpos.le
  have hNh : (N : ℝ) * h = σ' - σ := by
    rw [hh]
    field_simp
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have key : ∀ k : ℕ, k ≤ N → d₁ (γ σ) (γ (σ + k * h)) ≤ ENNReal.ofReal (k * h) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h' := (hVd (γ σ) (γ σ) (mem_of_mem_nhds (hV _)) (γ σ)
        (mem_of_mem_nhds (hV _))).trans (hlip σ σ)
      simpa using h'
    | succ k ih =>
      intro hk
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hkh : (k : ℝ) * h ≤ σ' - σ := by
        rw [← hNh]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      have hmem : σ + k * h ∈ Icc σ σ' :=
        ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) h0), by linarith⟩
      obtain ⟨τ, hτ⟩ := hleb _ hmem
      have h1 : γ (σ + k * h) ∈ V (γ τ) :=
        mem_preimage.1 (interior_subset (hτ (Metric.mem_ball_self hδ)))
      have h2 : γ (σ + ((k + 1 : ℕ) : ℝ) * h) ∈ V (γ τ) := by
        refine mem_preimage.1 (interior_subset (hτ ?_))
        rw [Metric.mem_ball, Real.dist_eq]
        push_cast
        rw [show σ + ((k : ℝ) + 1) * h - (σ + k * h) = h by ring, abs_of_nonneg h0]
        exact hhδ
      have hstep : d₂ (γ (σ + k * h)) (γ (σ + ((k + 1 : ℕ) : ℝ) * h)) ≤ ENNReal.ofReal h := by
        refine (hlip _ _).trans_eq ?_
        congr 1
        push_cast
        rw [show σ + k * h - (σ + ((k : ℝ) + 1) * h) = -h by ring, abs_neg, abs_of_nonneg h0]
      calc d₁ (γ σ) (γ (σ + ((k + 1 : ℕ) : ℝ) * h))
          ≤ d₁ (γ σ) (γ (σ + k * h)) + d₁ (γ (σ + k * h)) (γ (σ + ((k + 1 : ℕ) : ℝ) * h)) :=
            htri _ _ _
        _ ≤ ENNReal.ofReal (k * h) + ENNReal.ofReal h :=
            add_le_add (ih (by omega)) ((hVd _ _ h1 _ h2).trans hstep)
        _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * h) := by
            rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) h0) h0]
            congr 1
            push_cast
            ring
  have hfin := key N le_rfl
  rwa [hNh, show σ + (σ' - σ) = σ' by ring] at hfin

/-- **Local to global for unit-speed curves.** If `d₁` satisfies the triangle inequality and is
locally bounded by `d₂`, a continuous curve that is `1`-Lipschitz for `d₂` is `1`-Lipschitz for
`d₁`. -/
theorem le_ofReal_abs_of_locally_le {X : Type*} [TopologicalSpace X] (d₁ d₂ : X → X → ℝ≥0∞)
    (htri : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z)
    (hloc : ∀ p, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, d₁ x y ≤ d₂ x y)
    {γ : ℝ → X} (hγ : Continuous γ)
    (hlip : ∀ σ σ', d₂ (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'|) (σ σ' : ℝ) :
    d₁ (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'| := by
  rcases le_total σ σ' with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact le_ofReal_sub_of_locally_le d₁ d₂ htri hloc hγ hlip hle
  · have hfin := le_ofReal_sub_of_locally_le d₁ d₂ htri hloc (γ := fun τ => γ (-τ))
      (hγ.comp continuous_neg)
      (fun a b => (hlip (-a) (-b)).trans_eq (by rw [show -a - -b = -(a - b) by ring, abs_neg]))
      (neg_le_neg hle)
    simp only [neg_neg] at hfin
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    convert hfin using 2
    ring

/-- Two points of slice manifolds of the same time with the same space-time point have the same
dimension. -/
theorem dim_eq_of_coe_eq {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {m n : ℕ}
    (w : SliceManifold F t m) (z : SliceManifold F t n)
    (h : ((w : F.regularPart) : F.SpaceTime) = ((z : F.regularPart) : F.SpaceTime)) : m = n := by
  obtain ⟨φ, hφ, a, rfl⟩ := w.exists_eq_toSliceManifold
  exact hφ.2.symm.trans (z.dim_eq_of_toSpaceTime_eq φ hφ.1.1 h)

end WindowLineComponentLeavesProof

open WindowLineComponentLeavesProof

/-- **(γ1b-3): `1`-Lipschitz curves in an open set are `1`-Lipschitz for the restricted
metric.** -/
theorem openSubsetLipschitzLift : OpenSubsetLipschitzLiftStatement.{u} := by
  intro d _ M _ _ _ _ g U γ hγ hlip σ σ'
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 d)
  refine le_ofReal_abs_of_locally_le (fun x y => riemannianEDistOf (g.restrictOpen U) x y)
    (fun x y => riemannianEDistOf g (x : M) (y : M))
    (fun x y z => riemannianEDistOf_triangle _ x y z) ?_ hγ hlip σ σ'
  intro p
  obtain ⟨V, hV, hVeq⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g U p
  exact ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
    fun x hx y hy => (hVeq x y hx hy).le⟩

attribute [local instance] neZero_finrank_euclidean_four

/-- **(γ1b-1): the slice line in the slice manifold.** -/
theorem windowSliceManifoldLine : WindowSliceManifoldLineStatement.{u} := by
  intro R yinf hdata x a
  have hxt : ((((x : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ)) = -5 / 8 := x.time_val
  have ht : (-5 / 8 : ℝ) ∈ R.times := by
    rw [← hxt]
    exact Subtype.property _
  let tt : R.times := ⟨-5 / 8, ht⟩
  have hxreg : (⟨tt, SliceManifold.toSlice ht x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    rw [SliceManifold.mk_toSlice]
    exact (x : R.flow.regularPart).2
  obtain ⟨γ, hγ0, hreg, hlipγ, hcal⟩ :=
    hdata.2.2 tt ⟨by norm_num, by norm_num⟩ (SliceManifold.toSlice ht x) hxreg a
  have hγc : Continuous γ := hlipγ.continuous
  have hacc : ∀ m : ℕ, SliceManifold R.flow (-5 / 8) m → IsLeftAccumulationTime R.times (-5 / 8) :=
    fun _ _ => SliceManifold.isLeftAccumulationTime_of_ne_zero (by norm_num) x
  have e4 := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := 4) ht (hacc 4)
  -- every regular point of the slice lies in a slice manifold of some dimension
  have hcover : ∀ y : R.flow.Slice tt, (⟨tt, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∃ m, ∃ w : SliceManifold R.flow (-5 / 8) m, SliceManifold.toSlice ht w = y := by
    intro y hy
    obtain ⟨φ, hφ, ⟨b, s, hs⟩, hp⟩ := hy
    have hpt : s = -5 / 8 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp
    subst hpt
    have hopen : (-5 / 8 : ℝ) ∈ φ.openTimes := ⟨hs, hφ⟩
    obtain ⟨w, hw⟩ := (SliceManifold.mem_range_coe_iff (F := R.flow) (t := -5 / 8)
      (n := φ.dim)).2 ⟨φ, ⟨hopen, rfl⟩, b, hp⟩
    exact ⟨φ.dim, w, (SliceManifold.toSlice_eq_iff ht w y).2 hw⟩
  let G : Set ℝ := γ ⁻¹' range (SliceManifold.toSlice (F := R.flow) (n := 4) ht)
  have hGo : IsOpen G := e4.isOpen_range.preimage hγc
  have hGc : IsOpen Gᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    obtain ⟨m, w, hw⟩ := hcover (γ σ) (hreg σ)
    have em := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := m) ht (hacc m)
    refine Filter.mem_of_superset
      (hγc.continuousAt.preimage_mem_nhds (em.isOpen_range.mem_nhds ⟨w, hw⟩)) ?_
    rintro τ ⟨w', hw'⟩ ⟨z, hz⟩
    have hm : m = 4 := dim_eq_of_coe_eq w' z
      ((SliceManifold.mk_toSlice ht w').symm.trans (by
        rw [hw', ← hz]
        exact SliceManifold.mk_toSlice ht z))
    subst hm
    exact hσ ⟨w, hw⟩
  have hGuniv : G = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 hGc, hGo⟩ ⟨0, ⟨x, hγ0.symm⟩⟩
  have hG : ∀ σ, ∃ w : SliceManifold R.flow (-5 / 8) 4, SliceManifold.toSlice ht w = γ σ :=
    fun σ => show σ ∈ G by rw [hGuniv]; exact mem_univ σ
  choose Γ hΓ using hG
  have hcomp : SliceManifold.toSlice ht ∘ Γ = γ := funext hΓ
  have hpt : ∀ z : SliceManifold R.flow (-5 / 8) 4,
      ((z : R.flow.regularPart) : R.flow.SpaceTime) = ⟨tt, SliceManifold.toSlice ht z⟩ :=
    fun z => (SliceManifold.mk_toSlice ht z).symm
  refine ⟨Γ, SliceManifold.injective_toSlice ht ((hΓ 0).trans hγ0),
    e4.isEmbedding.continuous_iff.2 (by rw [hcomp]; exact hγc), fun σ => ?_, fun σ σ' => ?_⟩
  · rw [hpt (Γ σ), hpt x, hΓ σ]
    exact hcal σ
  · refine le_ofReal_abs_of_locally_le (γ := Γ)
      (fun z w => riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4) z w)
      (fun z w => edist (SliceManifold.toSlice ht z) (SliceManifold.toSlice ht w))
      (fun z w v => riemannianEDistOf_triangle _ z w v) (fun p => ?_)
      (e4.isEmbedding.continuous_iff.2 (by rw [hcomp]; exact hγc)) (fun σ σ' => ?_) σ σ'
    · obtain ⟨V, hV, hVeq⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq ht p
      exact ⟨V, hV, fun z hz w hw => (hVeq z hz w hw).ge⟩
    · simp only [hΓ]
      refine (hlipγ.edist_le_mul σ σ').trans_eq ?_
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]

end RicciFlow.Bamler.Structure
