/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.OperatorLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderEstimate
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Passing the Lichnerowicz heat equation to a cylinder limit

The time derivative is recovered from local uniform convergence of the spatial
right-hand side, using Mathlib's differentiation theorem for uniform limits.
The sequence need only satisfy the equation eventually in a time neighborhood
of each tested point. This allows the domains of geometric charts to exhaust
the limiting cylinder.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

/-- Pointwise spatial-jet convergence along an arbitrary filter; a product filter
in the sequence index and time expresses joint convergence at a limiting time.
The inputs are arbitrary fixed vectors in the same spatial tangent space. -/
structure SpatialJetConvergence {α : Type*} (L : Filter α) (g : α → Metric) (G : Metric)
    (A : α → Two) (U : Two) (x : M) : Prop where
  metric : ∀ u v, Tendsto (fun a => (g a).inner x u v) L (𝓝 (G.inner x u v))
  tensor : ∀ u v, Tendsto (fun a => A a x (vec2 (I := I) u v)) L (𝓝 (U x (vec2 (I := I) u v)))
  second : ∀ i j u v, Tendsto (fun a => iterCov (g a) 2 (A a) 2 x (vec4 (I := I) i j u v))
    L (𝓝 (iterCov G 2 U 2 x (vec4 (I := I) i j u v)))
  curvature : ∀ u i j v, Tendsto (fun a => metricRm04StandardAt (g a) x u i j v) L
    (𝓝 (metricRm04StandardAt G x u i j v))

/-- The local spatial convergence implies convergence of the full heat operator. -/
theorem SpatialJetConvergence.operator {α : Type*} {L : Filter α} {g : α → Metric} {G : Metric}
    {A : α → Two} {U : Two} {x : M} (h : SpatialJetConvergence L g G A U x)
    (u v : TangentSpace I x) :
    Tendsto (fun a => lichnerowiczValue (g a) (A a) x u v) L (𝓝 (lichnerowiczValue G U x u v)) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hG (i j) := h.metric (b i) (b j)
  exact lichnerowiczValue_tendsto g G A U x b u v hG (fun i j => h.second (b i) (b j) u v)
    (fun i j => h.curvature u (b i) (b j) v) h.tensor (fun z w =>
      ricciTensor_tendsto_of_rm04 g G x b hG z w (fun i j => h.curvature (b i) z w (b j)))

/-- A limit of scalar components solves the limiting time equation if its values
converge pointwise and its approximating right-hand sides converge jointly near
each test time. The equations may only be valid on exhausting domains. -/
theorem time_derivative_limit {α : Type*} (L : Filter α) [NeBot L] {t d : ℝ}
    (f k : α → ℝ → ℝ) (u : ℝ → ℝ)
    (hk : Tendsto (fun q : α × ℝ => k q.1 q.2) (L ×ˢ 𝓝 t) (𝓝 d))
    (hp : ∀ᶠ q : α × ℝ in L ×ˢ 𝓝 t, HasDerivAt (f q.1) (k q.1 q.2) q.2)
    (hf : ∀ᶠ s in 𝓝 t, Tendsto (fun i => f i s) L (𝓝 (u s))) : HasDerivAt u d t := by
  have hu : TendstoUniformlyOnFilter k (fun _ => d) L (𝓝 t) :=
    tendstoUniformlyOnFilter_iff_tendsto.mpr
      (((tendsto_const_nhds (x := d)).prodMk_nhds hk).mono_right (nhds_le_uniformity d))
  exact hasDerivAt_of_tendstoUniformlyOnFilter (f := f) hu hp hf

/-- Closure of an actual parabolic tensor equation under local spatial-jet
convergence, without assuming convergence or existence of time derivatives of
the limit. -/
theorem lichnerowicz_heat_limit {α : Type*} (L : Filter α) [NeBot L] (O : Set ℝ) (hO : IsOpen O)
    (g : α → ℝ → Metric) (G : ℝ → Metric) (A : α → ℝ → Two) (U : ℝ → Two) (x : M)
    (hs : ∀ t ∈ O, SpatialJetConvergence (L ×ˢ 𝓝 t) (fun q => g q.1 q.2) (G t)
      (fun q => A q.1 q.2) (U t) x)
    (hp : ∀ t ∈ O, ∀ u v : TangentSpace I x, ∀ᶠ q : α × ℝ in L ×ˢ 𝓝 t,
      HasDerivAt (fun s => A q.1 s x (vec2 (I := I) u v))
        (lichnerowiczValue (g q.1 q.2) (A q.1 q.2) x u v) q.2)
    (t : ℝ) (ht : t ∈ O) (u v : TangentSpace I x) :
    HasDerivAt (fun s => U s x (vec2 (I := I) u v)) (lichnerowiczValue (G t) (U t) x u v) t := by
  apply time_derivative_limit L (fun i s => A i s x (vec2 (I := I) u v))
    (fun i s => lichnerowiczValue (g i s) (A i s) x u v) _ ((hs t ht).operator u v) (hp t ht u v)
  filter_upwards [hO.mem_nhds ht] with s hs'
  exact ((hs s hs').tensor u v).comp (tendsto_id.prodMk tendsto_const_nhds)

local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "PField" => Tensor0SField (I := P) (M := Cyl) (n := ∞)

/-- The native cylinder PDE follows from local spatial convergence on the time
interval and the geometric heat equation for the approximating tensors. -/
theorem cylinder_lichnerowicz_limit {α : Type*} (L : Filter α) [NeBot L]
    (O : Set ℝ) (hO : IsOpen O) {s T : ℝ} (hJ : Icc s T ⊆ O) (hT : T < 1)
    (g : α → ℝ → SmoothRiemannianMetric P Cyl) (G : ℝ → SmoothRiemannianMetric P Cyl)
    (A : α → ℝ → PField 2) (U : ℝ → PField 2)
    (hg : ∀ t (ht : t ∈ Icc s T), G t = roundShrinkingMetric t (ht.2.trans_lt hT))
    (hs : ∀ x : Cyl, ∀ t ∈ O, SpatialJetConvergence (L ×ˢ 𝓝 t) (fun q => g q.1 q.2) (G t)
      (fun q => A q.1 q.2) (U t) x)
    (hp : ∀ x : Cyl, ∀ t ∈ O, ∀ u v : TangentSpace P x, ∀ᶠ q : α × ℝ in L ×ˢ 𝓝 t,
      HasDerivAt (fun r => A q.1 r x (vec2 (I := P) u v))
        (lichnerowiczValue (g q.1 q.2) (A q.1 q.2) x u v) q.2)
    (hsym : ∀ t ∈ Icc s T, ∀ x u v, ∀ᶠ i in L,
      A i t x (vec2 (I := P) u v) = A i t x (vec2 (I := P) v u)) :
    SolvesShrinkingCylinderLichnerowicz U s T := by
  constructor
  · intro t ht x v w
    have present : Tendsto (fun i : α => (i, t)) L (L ×ˢ 𝓝 t) :=
      tendsto_id.prodMk tendsto_const_nhds
    have hv := ((hs x t (hJ ht)).tensor v w).comp present
    have hw := ((hs x t (hJ ht)).tensor w v).comp present
    exact tendsto_nhds_unique_of_eventuallyEq hv hw (hsym t ht x v w)
  · intro t ht ht' g' x ι _ _ b hb i j
    have htJ : t ∈ Icc s T := ⟨ht.1.le, ht.2⟩
    have hd := lichnerowicz_heat_limit L O hO g G A U x (hs x) (hp x) t (hJ htJ) (b i) (b j)
    rw [hg t htJ, lichnerowiczValue_eq_indexed (roundShrinkingMetric t ht') (U t) x b hb i j] at hd
    exact hd.hasDerivWithinAt

end BryantLaw
