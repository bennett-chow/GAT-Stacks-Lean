/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCutoffLimit

/-! # Smooth convergence of physical test functions in arbitrary parametrizations -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J) [Nonempty K.lim.Carrier]

/-- The global physical pushforward converges, in all spatial derivatives, in
any fixed smooth parametrization of any other chart. This common-parametrization
form permits taking finite sums of tests originating in different charts. -/
theorem mapCInf_chartPushforward_in_parameter (hS : Setting (B.subsequencePairs ρ) C J H)
    {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hK : t ∈ interior K.lim.times) (hL : t ∈ interior L.lim.times)
    (f : K.lim.Carrier → ℝ) (hf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {D : Set V} (hD : IsOpen D) (P : V → L.lim.Carrier)
    (hP : ContMDiffOn 𝓘(ℝ, V) (𝓡 L.lim.dim) ∞ P D) :
    let G := fun n => B.chartPushforwardAt K n (r n) f ∘ B.chartPointAt L n (r n) ∘ P
    let g := B.chartPushforwardLimit K (interior_subset hK) f ∘
      L.lim.slice ⟨t, interior_subset hL⟩ ∘ P
    MapCInfConvergenceOnCompacts D G g ∧ ContDiffOn ℝ ∞ g D := by
  let G (n : ℕ) := B.chartPushforwardAt K n (r n) f ∘ B.chartPointAt L n (r n)
  let g := B.chartPushforwardLimit K (interior_subset hK) f ∘ L.lim.slice ⟨t, interior_subset hL⟩
  have hl (z : V) (hz : z ∈ D) : ∃ T : Set V, IsOpen T ∧ z ∈ T ∧
      MapCInfConvergenceOnCompacts T (fun n => G n ∘ P) (g ∘ P) ∧ ContDiffOn ℝ ∞ (g ∘ P) T := by
    obtain ⟨m, a, x, U, hU, hx, hUa, hax, hc, hg, he⟩ :=
      B.exists_local_chartPushforward_limit K L hS hr hK hL f hf hfc (P z)
    let W := a '' U
    have hW : IsOpen W := a.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hUa
    let T := D ∩ P ⁻¹' W
    have hT : IsOpen T := hP.continuousOn.isOpen_inter_preimage hD hW
    let b := a.symm ∘ P
    have hb (u : V) (hu : u ∈ T) : b u ∈ U ∧ a (b u) = P u ∧ P u ∈ a.target := by
      obtain ⟨x, hx, heq⟩ := hu.2
      change a.symm (P u) ∈ U ∧ a (a.symm (P u)) = P u ∧ P u ∈ a.target
      rw [← heq]
      have hi : a.symm (a x) = x := a.left_inv (hUa hx)
      rw [hi]
      exact ⟨hx, rfl, a.map_source (hUa hx)⟩
    have hbc : ContDiffOn ℝ ∞ b T := contMDiffOn_iff_contDiffOn.mp
      (a.contMDiffOn_invFun.comp (hP.mono inter_subset_left) (fun u hu => (hb u hu).2.2))
    have hm : MapsTo b T U := fun u hu => (hb u hu).1
    have hh := MapCInfConvergenceOnCompacts.precomp_fixed_eventually hT hU hc hg he hbc hm
    have hlim : EqOn (g ∘ P) ((g ∘ a) ∘ b) T :=
      fun u hu => congrArg g (hb u hu).2.1.symm
    refine ⟨T, hT, ⟨hz, x, hx, hax⟩, ?_, (hg.comp hbc hm).congr hlim⟩
    exact hh.congr hT (fun n u hu => congrArg (G n) (hb u hu).2.1.symm) hlim
  constructor
  · exact MapCInfConvergenceOnCompacts.of_nhds fun z hz => by
      obtain ⟨T, hT, hzT, hc, _⟩ := hl z hz
      exact ⟨T, hT.mem_nhds hzT, hc⟩
  · intro z hz
    obtain ⟨T, hT, hzT, _, hc⟩ := hl z hz
    exact ((hc z hzT).contDiffAt (hT.mem_nhds hzT)).contDiffWithinAt

end BryantBlueprint.PhysicalSourceSlabs
