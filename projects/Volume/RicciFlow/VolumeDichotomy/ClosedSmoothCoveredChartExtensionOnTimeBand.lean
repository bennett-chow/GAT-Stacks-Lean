/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTimeBandCharacteristicSuspension
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeMaps

/-! # A smooth realization of a local suspended chart on its true physical time band -/
noncomputable section
open Set Filter Function Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Extend the product realization outside a smaller physical band by a smooth time
change. On its interior the point and the entire differential are exactly those of the
original clock chart. The spatial variable stays on the chosen open set. -/
theorem exists_smooth_covered_chart_realization_on_time_band {I : Set ℝ} {F : MetricFlow.{u} I}
    {H : ℝ≥0} (conc : F.IsHConcentrated H) {A : Set F.RegularChart} {n : ℕ}
    (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n) (V : Opens φ.Carrier)
    {l a b u : ℝ} (la : l < a) (ab : a ≤ b) (bu : b < u)
    (band : Ioo l u ⊆ φ.toRegularPartChart.interiorTimeDomain) :
    let J := (𝓘(ℝ)).prod (𝓡 φ.dim)
    ∃ (e : ℝ × V → CoveredRegularSpacetime F A n), ContMDiff J (coveredSpacetimeModel n) ∞ e ∧
      ∀ (q : ℝ) (inside : q ∈ Ioo a b) (x : V),
        let s : φ.toRegularPartChart.interiorTimeDomain :=
          ⟨q,band ⟨la.trans inside.1,inside.2.trans bu⟩⟩
        e (q,x) = φ.toCoveredRegularSpacetime hφ hn (s,x.val) ∧
        ∀ v : TangentSpace J (q,x),
          mfderiv J (coveredSpacetimeModel n) e (q,x) v =
            mfderiv J (coveredSpacetimeModel n) (φ.toCoveredRegularSpacetime hφ hn) (s,x.val)
              (v.1,mfderiv (𝓡 φ.dim) (𝓡 φ.dim) (Subtype.val : V → φ.Carrier) x v.2) := by
  intro J
  obtain ⟨θ, sm, inside, fixes⟩ := exists_smooth_time_into_interval_fixing_band la ab bu
  let T := φ.toRegularPartChart.interiorTimeDomain
  let τ (r : ℝ) : T := ⟨θ r,band (inside (mem_range_self r))⟩
  have smoothTime : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ τ := (ContMDiff.subtypeVal_comp_iff T τ).mp sm.contMDiff
  let χ := Prod.map τ (Subtype.val : V → φ.Carrier)
  have sch : ContMDiff J J ∞ χ := smoothTime.prodMap contMDiff_subtype_val
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      conc.transitionsTimeIndependent η
  have sf : ContMDiff J (coveredSpacetimeModel n) ∞ (φ.toCoveredRegularSpacetime hφ hn) :=
    φ.toRegularPartChart.contMDiff_toCoveredSpacetime compat (mem_image_of_mem _ hφ) hn
  refine ⟨φ.toCoveredRegularSpacetime hφ hn ∘ χ,sf.comp sch,?_⟩
  intro q hq x s
  have same : τ q = s := Subtype.ext (fixes (Ioo_subset_Icc_self hq))
  have point : χ (q,x) = (s,x.val) := Prod.ext same rfl
  refine ⟨congrArg _ point,?_⟩
  have eq : (Subtype.val ∘ τ) =ᶠ[𝓝 q] id :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hq.1 hq.2) fun _ h => fixes (Ioo_subset_Icc_self h)
  have deriv := eq.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
  have sub : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : T → ℝ) :=
    contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)
  rw [mfderiv_comp q (sub _) (smoothTime.mdifferentiableAt (by simp)),
    mfderiv_subtype_val,mfderiv_id] at deriv
  intro v
  have spatial : MDifferentiable (𝓡 φ.dim) (𝓡 φ.dim) (Subtype.val : V → φ.Carrier) :=
    contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)
  rw [mfderiv_comp (q,x) (sf.mdifferentiableAt (by simp)) (sch.mdifferentiableAt (by simp))]
  have timeVel : mfderiv 𝓘(ℝ) 𝓘(ℝ) τ q v.1 = v.1 := congrArg (fun D => D v.1) deriv
  have tangent : mfderiv J J χ (q,x) v =
      (v.1,mfderiv (𝓡 φ.dim) (𝓡 φ.dim) (Subtype.val : V → φ.Carrier) x v.2) := by
    rw [show χ = Prod.map τ (Subtype.val : V → φ.Carrier) from rfl,
      mfderiv_prodMap (smoothTime.mdifferentiableAt (by simp)) (spatial x)]
    exact Prod.ext timeVel rfl
  change mfderiv J (coveredSpacetimeModel n) (φ.toCoveredRegularSpacetime hφ hn) (χ (q,x))
    (mfderiv J J χ (q,x) v) = _
  rw [tangent]
  exact congrArg (fun z : T × φ.Carrier =>
    mfderiv J (coveredSpacetimeModel n) (φ.toCoveredRegularSpacetime hφ hn) z
      (v.1,mfderiv (𝓡 φ.dim) (𝓡 φ.dim) (Subtype.val : V → φ.Carrier) x v.2)) point

end RicciFlow.VolumeDichotomy
