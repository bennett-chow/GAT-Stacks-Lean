/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeshTrace
import RicciFlow.Analysis.Elliptic.TerminalSupport
import RicciFlow.Analysis.Elliptic.VerticalCharts
import RicciFlow.Topology.MetricSpace.JointTentRestart

/-! # The outgoing metric theorem from elliptic meshes -/

open Set Filter MeasureTheory
open scoped Topology

namespace Metric

/-- Deduce the outgoing marked and GH conclusions from meshes of
elliptic steps, trace estimates for fixed initial data, terminal
tests, current charts and the stated metric assumptions. -/
theorem marked_and_gh_of_elliptic_meshes {E T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (W : Type*) (n : ℕ)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure]
    (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (paths : ∀ᶠ t in p, HasShortCurves (a t))
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η →
      ∃ (R K : ℝ) (H : X → ℝ) (ψ : X → ℝ → ℝ) (F : Y × ℝ → ℝ)
        (u : T → ℕ → X → ℝ → ℝ),
        0 < R ∧ Continuous H ∧ Integrable H μ ∧ dist (b x) (b y) ≤ H x - H y + η ∧
        (∀ z, |H z| ≤ K) ∧ ContinuousOn F (univ ×ˢ Icc (-R) R) ∧
        (∀ z, ∀ r ∈ Icc (-R) R, ψ z r = F (b z, r)) ∧
        (∀ z, ConvexOn ℝ (Icc (-R) R) (ψ z) ∧ ∀ r ∈ Icc (-R) R,
          ψ z r ≤ ψ z 0 + r * H z + (1 + η) * r ^ 2 / 4) ∧
        (∀ s ∈ Icc (-R) R, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ t in p, ∀ i z, |u t i z s - ψ z s| ≤ ε) ∧
        ∀ᶠ t in p, HasJointTentCharts μ m (a t) (u t) ∧
          (∀ i, IsProfileMesh W n R ψ (u t i)) ∧
          ∀ᶠ i in atTop, Continuous (Function.uncurry (u t i)) ∧ HasVerticalCharts m R (u t i)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_joint_currents m μ π onto a b paths cover upper ?_
  intro x y η hη
  obtain ⟨R, K, H, ψ, F, u, hR, hH, iH, detects, bound, cf, pull, terminal, trace, data⟩ :=
    tests x y η hη
  have meshes := data.mono fun _ ht => ht.2.1
  have modulus : ∀ s ∈ Icc (-R) R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in 𝓝[Icc (-R) R] s, ∀ z, |ψ z r - ψ z s| ≤ ε := by
    intro s hs ε he
    filter_upwards [self_mem_nhdsWithin, uniform_at_parameter b cf hs he] with r hr close
    intro z
    rw [pull z r hr, pull z s hs]
    exact close z
  obtain ⟨e, he, uniform⟩ :=
    mesh_error_envelope (fun _ hε => uniform_mesh_trace meshes modulus trace hε)
  let d := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pd (i) : 0 < d i := by unfold d; positivity
  let L := K + (1 + η) * R / 4
  have lip : ∀ z, ∀ r ∈ Icc (-R) R, |ψ z r - ψ z 0| ≤ L * |r| :=
    fun z _ hr => Real.center_of_upper_support (terminal z).1 (terminal z).2 (bound z) hη hr
  refine ⟨R, H, ψ, e, fun _ => d, u, hR, hH, iH, detects, terminal, he, ?_⟩
  filter_upwards [data, uniform] with t ht err
  obtain ⟨charts, mesh, nodes⟩ := ht
  refine ⟨charts, hd, Eventually.of_forall pd, L, ?_⟩
  filter_upwards [nodes, hd.eventually (gt_mem_nhds hR)] with i hi small
  obtain ⟨osc, excess⟩ := (mesh i).bounds lip (fun z => (terminal z).2) (pd i) small.le
  exact ⟨hi.1, fun z => ⟨hi.2.convex ν z, err i z, osc z, excess z⟩⟩

end Metric
