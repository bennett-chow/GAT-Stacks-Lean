/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import RicciFlow.VolumeDichotomy.GlobalRegularComparison
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Compact comparison on one member of the regular smooth exhaustion

Bamler III, §15.1, uses one sequence of maps on increasing open domains.
At a fixed regular time each compact and its specified center must use the
same domain. Later comparisons on this domain are restrictions of those
same maps; the source row indices advance with the maps.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Compactness selects one open domain for the whole compact and its pole.
Here the open domains may live in spacetime and the fixed-time inclusion
only needs to be continuous. -/
theorem eventually_fixed_slice_insert_subset {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (ι : X → Z) (hι : Continuous ι) (V : ℕ → Opens Z)
    (hmono : Monotone V) (hcover : ∀ x, ∃ i, ι x ∈ V i)
    (x : X) {K : Set X} (hK : IsCompact K) :
    ∀ᶠ n in atTop, insert x K ⊆ ι ⁻¹' (V n : Set Z) := by
  have hcomp := (hK.insert x).image hι
  obtain ⟨n,hn⟩ := hcomp.elim_directed_cover (fun n => (V n : Set Z))
    (fun n => (V n).isOpen) (by
      rintro _ ⟨y,_,rfl⟩
      exact mem_iUnion.mpr (hcover y)) (fun i j =>
      ⟨max i j,hmono (le_max_left _ _),hmono (le_max_right _ _)⟩)
  filter_upwards [eventually_ge_atTop n] with m hnm y hy
  exact hmono hnm (hn (mem_image_of_mem ι hy))

variable {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
  {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens D) : MeasurableSpace U := borel U
private local instance (U : Opens D) : BorelSpace U := ⟨rfl⟩

/-- Row maps on the actual increasing domains. Each row has one embedding. -/
structure IncreasingRegularSliceMaps (D : Type*) [TopologicalSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] (N : Type*) [TopologicalSpace N]
    [ChartedSpace E N] where
  domain : ℕ → Opens D
  increasing : Monotone domain
  covers : ∀ x : D, ∃ n, x ∈ domain n
  seq : ℕ → ℕ
  strict : StrictMono seq
  embed : ∀ n, domain n → N
  localDiffeo : ∀ n, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (embed n)
  injective : ∀ n, Injective (embed n)

namespace IncreasingRegularSliceMaps
variable (A : IncreasingRegularSliceMaps (d := d) (E := E) D N)

/-- Restriction of the later row map to the selected fixed domain. -/
def tailMap (j i : ℕ) (x : A.domain j) : N :=
  A.embed (j + i) ⟨x.val,A.increasing (Nat.le_add_right j i) x.property⟩

omit [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] in
theorem tailMap_localDiffeo (j i : ℕ) :
    IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (A.tailMap j i) :=
  isLocalDiffeomorph_comp (A.localDiffeo (j + i)) (fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict
      (fun y : A.domain j => A.increasing (Nat.le_add_right j i) y.property)
      (isLocalDiffeomorph_subtype_val (I := 𝓡 d) (A.domain j) x))

omit [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] in
theorem tailMap_injective (j i : ℕ) : Injective (A.tailMap j i) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : A.domain (j + i) => z.val) (A.injective (j + i) h)

/-- The limit probability and all actual kernel rows are measured on the
prescribed maps. The hypotheses give smooth metric and locally uniform
density convergence and the local formula for the distinguished measure. -/
theorem exists_comparison_covering_compact
    (g : SmoothRiemannianMetric (𝓡 d) D)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    (w : ℕ → N → ℝ) (wlim : ∀ j, A.domain j → ℝ)
    (hsource : ∀ n, ν (A.seq n) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) N (G (A.seq n))).withDensity
        (fun x => ENNReal.ofReal (w (A.seq n) x)))
    (hw : ∀ᶠ i in atTop, Continuous (w (A.seq i)))
    (hmetric : ∀ j, MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (G (A.seq (j + i))) (A.tailMap j i) (A.tailMap_localDiffeo j i))
      (g.restrictOpen (A.domain j)) (g.restrictOpen (A.domain j)))
    (hdensity : ∀ j, TendstoLocallyUniformly
      (fun i x => w (A.seq (j + i)) (A.tailMap j i x)) (wlim j) atTop)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ : D → X) (hφ : MeasurableEmbedding φ)
    (hlimit : ∀ j, letI : SigmaCompactSpace (A.domain j) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 d) (A.domain j).isOpen)
      μ.comap (φ ∘ (Subtype.val : A.domain j → D)) =
        (riemannianVolumeMeasure (𝓡 d) (A.domain j) (g.restrictOpen (A.domain j))).withDensity
          (fun x => ENNReal.ofReal (wlim j x)))
    (x : D) (K : Set D) (hK : IsCompact K) :
    ∃ c : RegularSliceComparison g x G ν (fun C => μ.real (φ '' C)), K ⊆ c.domain := by
  obtain ⟨j,hj⟩ := (eventually_fixed_slice_insert_subset id continuous_id A.domain
    A.increasing A.covers x hK).exists
  have htail : StrictMono (fun i : ℕ => j + i) := fun _ _ h => Nat.add_lt_add_left h _
  let c := RegularSliceComparison.of_density g x (A.domain j) (hj (mem_insert x K))
    G ν (fun i => A.seq (j + i)) (A.strict.comp htail) (A.tailMap j) (A.tailMap_localDiffeo j)
    (A.tailMap_injective j) (hmetric j) w (wlim j) (fun i => hsource (j + i))
    ((htail.tendsto_atTop.eventually hw).mono fun i hi =>
      hi.comp (A.tailMap_localDiffeo j i).contMDiff.continuous)
    (hdensity j) μ φ (hφ.comp ((A.domain j).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
      (mα := borel (A.domain j)))) (hlimit j)
  exact ⟨c,fun _ hy => hj (mem_insert_of_mem x hy)⟩

end IncreasingRegularSliceMaps
end RicciFlow.VolumeDichotomy
