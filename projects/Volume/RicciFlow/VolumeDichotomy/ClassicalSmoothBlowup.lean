/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PointedLocalJointAtlas

/-! # From a classical pointed smooth blow-up to the canonical witness

The local coordinate description uses the original closed source and a
single sequence of time-independent pointed maps on increasing domains.
See Chow–Lu–Ni, GSM 77, Definition 6.34, and Chow–Kotschwar–Munteanu,
MSM 293, Definition 1.8. The source curvature divergence and arbitrary
positive rescaling factors are those in VolumeDichotomy02, lines 45–54.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

/-- Local Gram coefficient of the literal pullback of
λᵢ ḡ(tᵢ+s/λᵢ), using the differential of the i-th common spatial map. -/
def ClosedBlowupSource.comparisonGram (B : ClosedBlowupSource (E := E) (N := N))
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞))
    (n : ℕ) (p : M) (i j : Fin (Module.finrank ℝ E)) (w : ℝ × E) : ℝ :=
  let x := (extChartAt 𝓘(ℝ, E) p).symm w.2
  let G := scaleMetric (B.scale n) (B.scale_pos n)
    (B.flow.base.metric (B.time n+w.1/B.scale n))
  G.inner (Φ n x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ n) x (chartBasisVecFiber (I := 𝓘(ℝ, E)) p i x))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ n) x (chartBasisVecFiber (I := 𝓘(ℝ, E)) p j x))

/-- Ordinary pointed smooth convergence in coordinates on each finite
ancient band. Each source row may have its own smooth endpoint germ.
There are no time-dependent embeddings or comparison maps indexed by slabs. -/
structure ClassicalSmoothCanonicalBlowup (hn : normalizedGradientRicciSoliton g f) (o : M) where
  source : ClosedBlowupSource (E := E) (N := N)
  map : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞)
  increasing : Monotone (fun i => (map i).source)
  covers : ∀ x, ∃ i, x ∈ (map i).source
  base_mem : ∀ i, o ∈ (map i).source
  pointed : ∀ i, map i o = source.point i
  smooth_limit : ∀ A ≤ (0 : ℝ), ∀ p : M, ∃ V : Set E,
    IsOpen V ∧ extChartAt 𝓘(ℝ, E) p p ∈ V ∧ V ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
    (∀ᶠ n in atTop, ∀ i j z, z ∈ Icc A 0 ×ˢ V →
      ContDiffAt ℝ ∞ (source.comparisonGram map n p i j) z) ∧
    ∀ i j, MapCInfConvergenceOnCompacts (Icc A 0 ×ˢ V)
      (fun n => source.comparisonGram map n p i j)
      (fun w : ℝ × E => chartGramOnE (canonicalMetricFamily g f 1 hn.1 hn.2.1 w.1) p i j w.2)

namespace ClassicalSmoothCanonicalBlowup
variable (B : ClassicalSmoothCanonicalBlowup (N := N) hn o)

/-- The spatial map exhaustion and the basepoint agreement pass to the
appropriate tail for every slab of the same source. -/
def slabMaps {n : ℕ} (T : BlowupSlabTail B.source n) :
    PointedCGHMaps T.pointedSeq ((pointedCanonicalSlab g f hn o n).atTime 0) id where
  partialDiffeomorph i := B.map (T.offset+i)
  source_exhausts := by
    have he : ExhaustsByOpen (fun i => (B.map i).source) := {
      isOpen := fun i => (B.map i).open_source
      mono_step := fun i => B.increasing (Nat.le_succ i)
      subset := by
        intro K hK
        obtain ⟨i,hi⟩ := hK.elim_directed_cover _ (fun j => (B.map j).open_source)
          (fun x _ => mem_iUnion.mpr (B.covers x))
          (fun i j => ⟨max i j,B.increasing (le_max_left _ _),B.increasing (le_max_right _ _)⟩)
        exact ⟨i,fun j hij => hi.trans (B.increasing hij)⟩ }
    exact he.comp_subseq (show StrictMono (fun i : ℕ => T.offset+i) from
      fun _ _ h => Nat.add_lt_add_left h _)
  base_mem i := B.base_mem _
  basepoint_map i := B.pointed _

omit [NeZero (Module.finrank ℝ E)] in
/-- Restricting a common map to a slab changes only its row index. -/
theorem slabMaps_comparisonGram {n : ℕ} (T : BlowupSlabTail B.source n)
    (k : ℕ) (p : M) (i j : Fin (Module.finrank ℝ E)) (w : ℝ × E) :
    pointedComparisonGram (B.slabMaps T) k w.1 p i j w.2 =
      B.source.comparisonGram B.map (T.offset+k) p i j w := rfl

/-- The forward implication needed by the manuscript's main theorem.
Finite time tails, aligned maps, finite compact coordinate atlases, and
fixed-reference covariant convergence are all constructed. -/
def toCanonicalLimitWitness : CandidateCanonicalLimitWitness (N := N) g f hn o := by
  let tail (n : ℕ) := Classical.choice (exists_blowupSlabTail B.source n)
  apply candidateCanonicalLimitWitnessOfJointAtlases g f hn o B.source tail B.map
    (fun n => B.slabMaps (tail n)) (fun _ _ => rfl)
  intro n C hC a b hband
  refine nonempty_joint_atlas_of_local_comparison (B.slabMaps (tail n))
    (pointedCanonicalSlab g f hn o n).S.family.metric (Icc a b) ?_ C hC
  intro p
  have hleft : -((n : ℝ)+1) ≤ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  obtain ⟨V,hV,hp,hVt,hsm,hlim⟩ := B.smooth_limit _ hleft p
  let sel (i : ℕ) := (tail n).offset+i
  have hsel : StrictMono sel := fun _ _ hi => Nat.add_lt_add_left hi _
  refine ⟨V,hV,hp,hVt,?_,?_⟩
  · apply eventually_atTop.mp
    filter_upwards [hsel.tendsto_atTop.eventually hsm] with k hk i j z hz
    exact hk i j z ⟨hband hz.1,hz.2⟩
  · intro i j K hK hsub
    exact ((hlim i j).comp_subseq hsel) K hK (hsub.trans (prod_mono hband subset_rfl))

end ClassicalSmoothCanonicalBlowup
end RicciFlow.VolumeDichotomy
