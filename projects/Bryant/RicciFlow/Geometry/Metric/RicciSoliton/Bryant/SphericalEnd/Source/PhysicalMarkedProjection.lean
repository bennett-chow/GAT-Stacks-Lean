/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMarkedTests

/-! # A single smooth physical projection near a compact marked band -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal BigOperators
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v w
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}

/-- A compact band in a globally marked slice has one global smooth physical
projection at each stage. In all local inverses of the marking, these projections
converge smoothly to the identity on an open neighborhood of the entire band. -/
theorem exists_physical_marked_projection
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (ht : t ∈ (ofConjugateHeatFlowSupport μ).times)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, t ∈ interior (K i).lim.times)
    (θ : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩ → Euc 4) (hinj : Function.Injective θ)
    (hloc : ∀ i, IsLocalDiffeomorph (𝓡 (K i).lim.dim) (𝓡 4) ∞
      (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩))
    {T : Set (Euc 4)} (hT : IsCompact T)
    (hcov : T ⊆ ⋃ i, range (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩)) :
    ∃ (G : ℕ → S.Space → Euc 4) (O : Set (Euc 4)), IsOpen O ∧ T ⊆ O ∧
      (∀ n, ContMDiff (𝓡 4) (𝓡 4) ∞ (G n)) ∧
      ∀ (L : ConvergenceChart (B.subsequencePairs ρ) C J) (hL : t ∈ interior L.lim.times)
        (V : Set (Euc 4)) (_ : IsOpen V) (_ : V ⊆ O) (P : Euc 4 → L.lim.Carrier),
        ContMDiffOn (𝓡 4) (𝓡 L.lim.dim) ∞ P V →
        (∀ x ∈ V, θ (L.lim.slice ⟨t, interior_subset hL⟩ (P x)) = x) →
        MapCInfConvergenceOnCompacts V (fun n => G n ∘ B.chartPointAt L n (r n) ∘ P) id := by
  classical
  let Ω := ⋃ i, range (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩)
  have hΩ : IsOpen Ω := isOpen_iUnion fun i => (hloc i).isOpenMap.isOpen_range
  obtain ⟨Z, hZ, hTZ, hZΩ, hZc⟩ := exists_open_between_and_isCompact_closure hT hΩ hcov
  obtain ⟨η, hη, hη₀, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 4)
    (n := (⊤ : ℕ∞)) hT.isClosed (hTZ.trans (interior_maximal subset_closure hZ))
  obtain ⟨O, hO, hTO, hηO⟩ := mem_nhdsSet_iff_exists.mp hη
  have hsη : tsupport η ⊆ closure Z := closure_minimal (fun x hx => by
    by_contra hh
    exact hx (hη₀ x hh)) isClosed_closure
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let f (j : Fin 4) (x : Euc 4) := η x * e x j
  have hfs (j : Fin 4) : ContDiff ℝ ∞ (f j) :=
    η.contMDiff.contDiff.mul ((contDiff_apply ℝ ℝ j).comp e.contDiff)
  have hηc : HasCompactSupport (η : Euc 4 → ℝ) :=
    hZc.of_isClosed_subset (isClosed_tsupport _) hsη
  have hfc (j : Fin 4) : HasCompactSupport (f j) := hηc.mul_right
  choose G hG hc using fun j => B.exists_physical_marked_test hS hr ht K hK θ hinj hloc
    (f j) (hfs j) (hfc j) (tsupport_mul_subset_left.trans (hsη.trans hZΩ))
  let Ψ (n : ℕ) (p : S.Space) := e.symm (fun j => G j n p)
  refine ⟨Ψ, O, hO, hTO, fun n => e.symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.mpr fun j => hG j n), ?_⟩
  intro L hL V hV hVO P hP hright
  let χ (n : ℕ) := B.chartPointAt L n (r n) ∘ P
  have heq (j : Fin 4) : EqOn (fun x => e x j)
      (f j ∘ θ ∘ L.lim.slice ⟨t, interior_subset hL⟩ ∘ P) V := by
    intro x hx
    let Q := θ ∘ L.lim.slice ⟨t, interior_subset hL⟩ ∘ P
    have hQ : Q x = x := hright x hx
    have hηx : η x = 1 := hηO (hVO hx)
    change e x j = η (Q x) * e (Q x) j
    rw [hQ, hηx, one_mul]
  have hh (j : Fin 4) : MapCInfConvergenceOnCompacts V (fun n => G j n ∘ χ n)
      (fun x => e x j) := (hc j L hL V hV P hP).congr hV (fun _ => eqOn_refl _ _) (heq j)
  have hd (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => e x j) V :=
    ((contDiff_apply ℝ ℝ j).comp e.contDiff).contDiffOn
  have hst : ∀ᶠ n in atTop, ∀ j, ContDiffOn ℝ ∞ (G j n ∘ χ n) V := by
    filter_upwards [B.eventually_chartPointAt_pullMetric L hL hr (P 0)] with n hn
    exact fun j => contMDiffOn_iff_contDiffOn.mp ((hG j n).comp_contMDiffOn
      (hn.2.choose.contMDiff.comp_contMDiffOn hP))
  have hπ := RicciFlow.Analysis.mapCInf_pi_eventually hV hh hd (fun j => hst.mono fun _ h => h j)
  have hcomp := MapCInfConvergenceOnCompacts.comp_fixed_eventually hV isOpen_univ hπ
    (contDiffOn_pi.mpr hd) (mapsTo_univ ..) (hst.mono fun n hn =>
      ⟨contDiffOn_pi.mpr hn, mapsTo_univ ..⟩) e.symm e.symm.contDiff.contDiffOn
  exact hcomp.congr hV (fun _ => eqOn_refl _ _) (fun x _ => (e.symm_apply_apply x).symm)

end BryantBlueprint.PhysicalSourceSlabs
