/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapOperations
import Mathlib.Geometry.Manifold.BumpFunction

/-! The scalar-probe topology on actual smooth maps between manifolds. -/
noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
namespace SmoothManifoldMapTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Initial topology of all genuine smooth scalar probes. It is not a global instance. -/
@[instance_reducible]
def topology : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ :=
  ⨅ u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯,
    TopologicalSpace.induced (fun f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ => u.comp f)
      SmoothMapTopology.instTopologicalSpace

/-- Arbitrary-parameter universal property of the actual scalar-probe topology. -/
theorem continuous_iff_probes {P : Type*} [TopologicalSpace P]
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    Continuous[_, topology] f ↔
      ∀ u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯, Continuous (fun p => u.comp (f p)) := by
  change Continuous[_, ⨅ u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯,
    TopologicalSpace.induced (fun g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ => u.comp g)
      SmoothMapTopology.instTopologicalSpace] f ↔ _
  rw [continuous_iInf_rng]
  simp only [continuous_induced_rng, Function.comp_def]

/-- For scalar targets the new named topology equals the installed smooth topology. -/
theorem topology_scalar [FiniteDimensional ℝ E] :
    topology (E := E) (M := M) (F := ℝ) (N := ℝ) =
      SmoothMapTopology.instTopologicalSpace := by
  apply le_antisymm
  · let oneMap : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
    have h := iInf_le (fun u : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ =>
      TopologicalSpace.induced (fun f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => u.comp f)
        SmoothMapTopology.instTopologicalSpace) oneMap
    have he : (fun f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => oneMap.comp f) = id := by
      funext f
      ext x
      rfl
    change (⨅ u : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯,
      TopologicalSpace.induced (fun f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => u.comp f)
        SmoothMapTopology.instTopologicalSpace) ≤ _
    simpa only [he, induced_id] using h
  · exact le_iInf fun u => (SmoothMapTopology.continuous_postcomp u).le_induced

/-- Fixed smooth postcomposition is continuous for the actual probe topology. -/
theorem continuous_postcomp {G Q : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace Q] [ChartedSpace G Q]
    (g : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), Q⟯) :
    Continuous[topology, topology]
      (fun f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ => g.comp f) := by
  let := topology (E := E) (M := M) (F := F) (N := N)
  apply (continuous_iff_probes _).mpr
  intro u
  exact (continuous_iff_probes id).mp continuous_id (u.comp g)

variable [FiniteDimensional ℝ F] [T2Space N] [IsManifold 𝓘(ℝ, F) ∞ N]

private theorem scalar_probe_open_control (y : N) {U : Set N} (hU : U ∈ 𝓝 y) :
    ∃ u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯, u y = 1 ∧
      ∀ z, u z ≠ 0 → z ∈ U := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, F)) y).mem_iff.mp hU
  refine ⟨⟨b, b.contMDiff⟩, b.eq_one, fun z hz => hb ?_⟩
  exact subset_closure hz

/-- Genuine smooth scalar probes detect ordinary continuity into a manifold. -/
theorem continuous_of_scalar_probes {P : Type*} [TopologicalSpace P] (f : P → N)
    (h : ∀ u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯, Continuous (fun p => u (f p))) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨u, hu, hctrl⟩ := scalar_probe_open_control (F := F) (f p) hU
  have hn : {r : ℝ | r ≠ 0} ∈ 𝓝 (u (f p)) := by
    apply isClosed_singleton.isOpen_compl.mem_nhds
    change u (f p) ≠ 0
    rw [hu]
    norm_num
  exact ((h u).continuousAt.eventually hn).mono fun q hq => hctrl (f q) hq

/-- Joint evaluation of an actual smooth map and a variable point is continuous. -/
theorem continuous_eval [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] :
    let := topology (E := E) (M := M) (F := F) (N := N)
    Continuous (fun z : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ × M => z.1 z.2) := by
  let := topology (E := E) (M := M) (F := F) (N := N)
  apply continuous_of_scalar_probes (F := F)
  intro u
  have hc : Continuous (fun f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ => u.comp f) :=
    (continuous_iff_probes id).mp continuous_id u
  exact SmoothMapTopology.continuous_eval.comp
    ((hc.comp continuous_fst).prodMk continuous_snd)

/-- The actual forgetful map to compact-open continuous maps. -/
def toContinuousMap (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) : C(M, N) :=
  ⟨f, f.contMDiff.continuous⟩

/-- Forgetting derivatives is continuous. -/
theorem continuous_toContinuousMap [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M] :
    Continuous[topology, _]
      (toContinuousMap : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ → C(M, N)) := by
  let := topology (E := E) (M := M) (F := F) (N := N)
  exact ContinuousMap.continuous_of_continuous_uncurry _ continuous_eval

/-- The scalar probes separate actual smooth maps. -/
theorem t2Space [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] :
    @T2Space C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ topology := by
  let := topology (E := E) (M := M) (F := F) (N := N)
  apply T2Space.of_injective_continuous (f := toContinuousMap)
  · intro f g h
    ext x
    exact congrArg (fun h : C(M, N) => h x) h
  · exact continuous_toContinuousMap

omit [FiniteDimensional ℝ F] [T2Space N] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Constant manifold-valued maps depend continuously on their values. -/
theorem continuous_const :
    Continuous[_, topology]
      (fun y : N => (⟨fun _ : M => y, contMDiff_const⟩ :
        C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)) := by
  apply (continuous_iff_probes _).mpr
  intro u
  have hc : Continuous (fun y : N => u y • (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)) :=
    u.contMDiff.continuous.smul _root_.continuous_const
  convert hc using 1
  funext y
  ext x
  change u y = u y * 1
  exact (mul_one _).symm

end SmoothManifoldMapTopology
