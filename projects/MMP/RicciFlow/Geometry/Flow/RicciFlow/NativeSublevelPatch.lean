/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelLocal
import DifferentialGeometry.Topology.Manifold.RegularLevel.Coordinates

/-! # Regular sublevel charts for physical zero trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The normal coordinate increases toward the inside. The two nested
neighborhoods leave room to confine the smooth trace trials. -/
structure NativeSublevelPatch (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (x : M) where
  n : ℕ
  coord : PartialDiffeomorph 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    M (ℝ × EuclideanSpace ℝ (Fin n)) ∞
  height : ∀ y ∈ coord.source, (coord y).1 = l - ρ y
  U : Set M
  K : Set M
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  buffer : closure U ⊆ interior K
  compact_K : IsCompact K
  inside : K ⊆ coord.source

/-- One compact support in the chart works for the function and all first-order trials. -/
def nativeSublevelPatchTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (K : Set M) (u : M → ℝ) : Prop :=
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  let T := fun (v : M → ℝ) x => v x ^ 2 + normGradSqFun g v x
  nativeSublevelTrace g ρ l u ∧ tsupport u ⊆ K ∧
    ∃ v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ j, tsupport (v j : M → ℝ) ⊆ K ∩ {y | ρ y < l}) ∧
      (∀ j, Integrable (T (fun x => u x - v j x)) μ) ∧
      Tendsto (fun j => ∫ x, T (fun y => u y - v j y) x ∂μ) atTop (𝓝 0)

/-- The chart and compact buffer are independent of the physical metric. -/
def nativeSublevelPatchContract (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) : Prop :=
  IsCompact (domain ρ l) → RegularLevel (E := E) ρ l →
    ∀ x, ρ x = l → ∃ P : NativeSublevelPatch ρ l x,
      ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : M → ℝ),
        nativeSublevelTrace g ρ l u → tsupport u ⊆ P.U →
          nativeSublevelPatchTrace g ρ l P.K u

omit [SigmaCompactSpace M] in
private lemma inward_patch (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ)
    (hr : RegularLevel (E := E) ρ l) (x : M) (hx : ρ x = l) :
    Nonempty (NativeSublevelPatch ρ l x) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hp : 0 < Module.finrank ℝ E := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with he | hp
    · let : Subsingleton E := Module.finrank_zero_iff.mp he
      have hz : Module.finrank ℂ E = 0 := Module.finrank_zero_iff.mpr inferInstance
      exact False.elim ((zero_rank_regular_level_empty hz ρ l hr).false ⟨x, hx⟩)
    exact hp
  let n := Module.finrank ℝ E - 1
  have hn : Module.finrank ℝ E = n + 1 := (Nat.sub_add_cancel hp).symm
  let r := (fun _ : M => l) - (ρ : M → ℝ)
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ r := contMDiff_const.sub ρ.contMDiff
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) r x ≠ 0 := by
    change mvfderiv 𝓘(ℝ, E) ((fun _ : M => l) - (ρ : M → ℝ)) x ≠ 0
    rw [mvfderiv_sub mdifferentiableAt_const (ρ.contMDiff.mdifferentiable (by simp) x),
      mvfderiv_const, zero_sub, neg_ne_zero]
    exact hr x hx
  obtain ⟨Φ, hxΦ, _, hh⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_product_coordinates_of_contMDiffOn
      𝓘(ℝ, E) hn isOpen_univ hs.contMDiffOn (mem_univ x) hd
  obtain ⟨L, hl, hxl, he⟩ := exists_compact_subset Φ.open_source hxΦ
  obtain ⟨K, hk, hsub, hk'⟩ := exists_compact_between hl Φ.open_source he
  exact ⟨⟨n, Φ, hh, interior L, K, isOpen_interior, hxl,
    (closure_minimal interior_subset hl.isClosed).trans hsub, hk, hk'⟩⟩

/-- At every regular point, one chart confines all the minimal trace approximations. -/
theorem native_sublevel_patch (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) :
    nativeSublevelPatchContract ρ l := by
  intro hc hr x hx
  obtain ⟨P⟩ := inward_patch ρ l hr x hx
  refine ⟨P, ?_⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨χ, ho, hz, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
    isClosed_closure P.buffer (n := ⊤)
  have hχ : tsupport (χ : M → ℝ) ⊆ P.K :=
    closure_minimal (fun y hy => Classical.byContradiction fun h => hy (hz y h))
      P.compact_K.isClosed
  intro g u hu hs
  unfold nativeSublevelPatchTrace
  intro μ T
  refine ⟨hu, hs.trans (subset_closure.trans (P.buffer.trans interior_subset)), ?_⟩
  have heq (y : M) : χ y * u y = u y := by
    by_cases hy : y ∈ tsupport u
    · rw [ho.self_of_nhdsSet y (subset_closure (hs hy)), one_mul]
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  obtain ⟨C, _, hm⟩ := native_sublevel_multiplier g ρ l hc hr χ
  obtain ⟨hu', _, _, _, v, hv, hi, ht⟩ := hu
  let w : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun n =>
    ⟨fun y => χ y * v n y, χ.contMDiff.mul (v n).contMDiff⟩
  refine ⟨w, fun n => subset_inter (tsupport_mul_subset_left.trans hχ)
    (tsupport_mul_subset_right.trans (hv n).2), ?_⟩
  let e := fun n y => u y - w n y
  have hb (n : ℕ) : Integrable (T (e n)) μ ∧
      (∫ y, T (e n) y ∂μ) ≤ C * ∫ y, T (fun z => u z - v n z) y ∂μ := by
    have ha := (hm (fun z => u z - v n z)
      (fun y hy => (hu' y hy).sub ((v n).contMDiff y))).1 (hi n)
    have h : e n = fun y => χ y * (u y - v n y) := by
      funext y
      rw [mul_sub, heq]
      rfl
    rw [h]
    exact ha
  refine ⟨fun n => (hb n).1, ?_⟩
  have hl := ht.const_mul C
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => integral_nonneg fun y =>
      add_nonneg (sq_nonneg _) (metric_inner_self_nonneg g y _)) (fun n => (hb n).2)

end DifferentialGeometry.PDE.RicciFlow
end
