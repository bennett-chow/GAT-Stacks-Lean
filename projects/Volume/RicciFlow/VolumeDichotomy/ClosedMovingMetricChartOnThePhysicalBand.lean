/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonProductChartEmbedding

/-! # Local time-dependent coordinates in the physical topology of the model -/

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.VolumeDichotomy

/-- An open spacetime embedding in fixed soliton coordinates remains an open embedding
under a jointly continuous family of coordinate homeomorphisms with jointly continuous
inverses, on an open spatial patch and a shorter open physical time interval. -/
theorem soliton_moving_coordinates_openEmbedding {M Z : Type*}
    [TopologicalSpace M] [TopologicalSpace Z] {J K : Set ℝ}
    (openK : IsOpen K) (sub : K ⊆ J) (U : Opens M)
    (q : M × J → Z) (hq : IsOpenEmbedding q) (Φ : K → M ≃ₜ M)
    (forward : Continuous (fun p : M × K => Φ p.2 p.1))
    (backward : Continuous (fun p : M × K => (Φ p.2).symm p.1)) :
    IsOpenEmbedding (fun p : U × K => q (Φ p.2 p.1.val,⟨p.2,sub p.2.2⟩)) := by
  let changeMap : M × K ≃ₜ M × K := {
    toFun p := (Φ p.2 p.1,p.2)
    invFun p := ((Φ p.2).symm p.1,p.2)
    left_inv := fun ⟨x,t⟩ => Prod.ext ((Φ t).symm_apply_apply x) rfl
    right_inv := fun ⟨x,t⟩ => Prod.ext ((Φ t).apply_symm_apply x) rfl
    continuous_toFun := forward.prodMk continuous_snd
    continuous_invFun := backward.prodMk continuous_snd }
  have incl : IsOpenEmbedding (inclusion sub) :=
    IsOpenEmbedding.inclusion sub (openK.preimage continuous_subtype_val)
  exact ((hq.comp (IsOpenEmbedding.id.prodMap incl)).comp changeMap.isOpenEmbedding).comp
    (U.isOpen.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id (X := K)))

/-- On the physical soliton band, the local coordinate changes used by the canonical
Ricci flow give the exact open spacetime map required in a native regular chart. -/
theorem soliton_moving_model_chart_spacetime_openEmbedding
    {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow I} {μ : F.ConjugateHeatFlow}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) (o : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ) - s)))
    (inc : Ioo (-2 : ℝ) (-1) ⊆ I) {M : Type*} [TopologicalSpace M]
    (j : M → X) (hj : IsOpenEmbedding j) {K : Set ℝ} (openK : IsOpen K)
    (sub : K ⊆ Ioo (-2 : ℝ) (-1)) (U : Opens M) (Φ : K → M ≃ₜ M)
    (forward : Continuous (fun p : M × K => Φ p.2 p.1))
    (backward : Continuous (fun p : M × K => (Φ p.2).symm p.1)) :
    IsOpenEmbedding (fun p : U × K =>
      (⟨⟨p.2,inc (sub p.2.2)⟩,A.phiInv ⟨p.2,inc (sub p.2.2)⟩ (j (Φ p.2 p.1.val))⟩ :
        F.SpaceTime)) :=
  soliton_moving_coordinates_openEmbedding openK sub U _
    (soliton_metric_chart_spacetime_openEmbedding A o a b ha hb drift inc j hj) Φ forward backward

/-- A canonical chart centered at physical time minus one covers the fixed model
basepoint at times strictly before minus one as well. The preimage is obtained
with the inverse coordinate flow, so it can vary with time. -/
theorem soliton_moving_chart_covers_basepoint_before_unit_time {M : Type*} [TopologicalSpace M]
    (Φ : ℝ → M ≃ₜ M) (x : M) (U : Opens M) (xU : x ∈ U)
    (inverse : ContinuousAt (fun t => (Φ t).symm x) (-1 : ℝ))
    (unit : Φ (-1) x = x) {J : Set ℝ} (near : J ∈ 𝓝 (-1 : ℝ)) :
    ∃ t ∈ J ∩ Ioo (-2 : ℝ) (-1), ∃ y : U, Φ t y.val = x := by
  have fix : (Φ (-1)).symm x = x := (Φ (-1)).symm_apply_eq.mpr unit.symm
  have atUnit : (Φ (-1)).symm x ∈ U := by rwa [fix]
  have inside : ∀ᶠ t in 𝓝 (-1 : ℝ), (Φ t).symm x ∈ U :=
    inverse.eventually (U.isOpen.mem_nhds atUnit)
  have hit : ∀ᶠ t in 𝓝[<] (-1 : ℝ), t ∈ J ∩ Ioo (-2 : ℝ) (-1) ∧ (Φ t).symm x ∈ U := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,Ioo_mem_nhdsLT (by norm_num : (-2 : ℝ) < -1),
      mem_nhdsWithin_of_mem_nhds inside] with t hJ hI hU
    exact ⟨⟨hJ,hI⟩,hU⟩
  obtain ⟨t,live,loc⟩ := hit.exists
  exact ⟨t,live,⟨(Φ t).symm x,loc⟩,(Φ t).apply_symm_apply x⟩

end RicciFlow.VolumeDichotomy
