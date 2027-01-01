/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SNCSectionCapacity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Native Hermitian section cutoffs

Scalar restriction and rank-one frame coordinates use the original charted topology
and bundle atlas. The global single profile is the profile of the actual squared
Hermitian norm; local capacity is transported only through the supplied SNC chart.
-/

noncomputable section
open Set Filter MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.MixedLogCapacity
open scoped Bundle Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

universe u v w z

/-- Restrict complex smoothness to real smoothness on the same original charts. -/
theorem contMDiffOn_restrict_scalars
    {E : Type u} {E' : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E']
    [IsScalarTower ℝ ℂ E'] {M : Type w} {M' : Type z}
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {U : Set M}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f U) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f U := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

/-- The original complex bundle atlas has a real vector bundle structure. -/
theorem vectorBundle_real
    (M : Type u) [TopologicalSpace M] (V : M → Type v)
    [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] : VectorBundle ℝ ℂ V := by
  let lin (e : Trivialization ℂ (π ℂ V)) [MemTrivializationAtlas e] : e.IsLinear ℝ :=
    ⟨fun x hx => ((e.linearEquivAt ℂ x hx).toLinearMap.restrictScalars ℝ).isLinear⟩
  refine ⟨fun e _ => lin e, ?_⟩
  intro e e' _ _
  have h := (ContinuousLinearMap.continuous_restrictScalars (𝕜 := ℂ) (E := ℂ)
    (F := ℂ) ℝ).comp_continuousOn (continuousOn_coordChange (R := ℂ) e e')
  apply h.congr
  intro x hx
  ext v
  change e.coordChangeL ℝ e' x v = e.coordChangeL ℂ e' x v
  rw [e.coordChangeL_apply' e' hx, e.coordChangeL_apply' e' hx]


/-- Smooth complex transition maps give smooth real transition maps on the same atlas. -/
theorem contMDiffVectorBundle_real
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    (V : M → Type w) [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle ℂ V]
    [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] :
    ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, E) := by
  constructor
  intro e e' _ _
  have h := contMDiffOn_restrict_scalars
    (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) e e')
  have ht := (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).contMDiff (n := ∞)
  apply (ht.comp_contMDiffOn h).congr
  intro x hx
  ext v
  change e.coordChangeL ℝ e' x v = e.coordChangeL ℂ e' x v
  rw [e.coordChangeL_apply' e' hx, e.coordChangeL_apply' e' hx]

section Line

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type w} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  {U : Set M} {e : ∀ x, V x}

omit [VectorBundle ℂ ℂ V] in
/-- A rank-one local frame vector is nonzero on its domain. -/
theorem frame_ne_zero (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    {x : M} (hx : x ∈ U) : e x ≠ 0 :=
  (he.linearIndependent hx).ne_zero 0

omit [VectorBundle ℂ ℂ V] in
/-- The native rank-one frame coefficient reconstructs each fiber vector. -/
theorem frame_coeff_smul (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (t : ∀ x, V x) {x : M} (hx : x ∈ U) : t x = he.coeff 0 x (t x) • e x := by
  simpa using he.coeff_sum_eq t hx

/-- Actual arbitrary frame coefficients equal the quotient in any compatible trivialization. -/
theorem frame_coeff_quotient
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (t : ∀ x, V x) (tr : Trivialization ℂ (π ℂ V)) [MemTrivializationAtlas tr]
    {x : M} (hx : x ∈ U ∩ tr.baseSet) :
    (tr (TotalSpace.mk' ℂ x (e x))).2 ≠ 0 ∧
    he.coeff 0 x (t x) = (tr (TotalSpace.mk' ℂ x (t x))).2 /
      (tr (TotalSpace.mk' ℂ x (e x))).2 := by
  have hn : tr.linearEquivAt ℂ x hx.2 (e x) ≠ 0 :=
    (tr.linearEquivAt ℂ x hx.2).map_ne_zero_iff.mpr (frame_ne_zero he hx.1)
  refine ⟨hn, (eq_div_iff hn).2 ?_⟩
  have h := congrArg (tr.linearEquivAt ℂ x hx.2) (frame_coeff_smul he t hx.1)
  simpa only [map_smul, smul_eq_mul, Trivialization.linearEquivAt_apply] using h.symm

variable [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

/-- Smoothness of coefficients in an arbitrary rank-one local frame. -/
theorem contMDiffOn_frame_coeff
    (hU : IsOpen U)
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (t : ∀ x, V x)
    (ht : ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (t x)) U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun x => he.coeff 0 x (t x)) U := by
  intro x hx
  let tr := trivializationAt ℂ V x
  have hxtr : x ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have htx := (tr.contMDiffAt_section_iff hxtr).1 (ht.contMDiffAt (hU.mem_nhds hx))
  have hex := (tr.contMDiffAt_section_iff hxtr).1 (he.contMDiffAt hU hx 0)
  have hh := htx.div₀ hex (frame_coeff_quotient he t tr ⟨hx, hxtr⟩).1
  apply (hh.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU.mem_nhds hx, tr.open_baseSet.mem_nhds hxtr] with y hy hytr
  exact (frame_coeff_quotient he t tr ⟨hy, hytr⟩).2

end Line

section NativeLine
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type w} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]

/-- The native holomorphic smooth section type of the original complex line bundle. -/
abbrev HolSection := ContMDiffSection 𝓘(ℂ, E) ℂ ∞ V
/-- The native real smooth positive metric on the same fiber-bundle atlas. -/
abbrev LineMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ ℂ V

/-- Pointwise invariance of the actual real metric under multiplication by i. -/
def IsHermitian (h : LineMetric (E := E) (V := V)) : Prop :=
  ∀ x (v w : V x), h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w

/-- The actual squared Hermitian norm of the native section. -/
def normSquare (h : LineMetric (E := E) (V := V)) (σ : HolSection (E := E) (V := V))
    (x : M) : ℝ := h.inner x (σ x) (σ x)

/-- The complement of the original section zero set. -/
def regular (σ : HolSection (E := E) (V := V)) : Set M := {x | σ x ≠ 0}

/-- The single global profile of the actual squared Hermitian norm. -/
def globalProfile (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) (x : M) : ℝ := by
  classical
  exact if normSquare h σ x = 0 then 0 else
    DifferentialGeometry.Analysis.CutoffProfile.value
      (-Real.log (normSquare h σ x) / ((k : ℝ) + 1))

/-- The negative logarithm of the actual frame-vector squared norm. -/
def frameWeight (h : LineMetric (E := E) (V := V)) (e : ∀ x, V x) (x : M) : ℝ :=
  -Real.log (h.inner x (e x) (e x))


omit [VectorBundle ℂ ℂ V] [∀ x, Module ℂ (V x)] in
/-- Positive definiteness gives nonnegativity of the actual section norm square. -/
theorem normSquare_nonneg (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (x : M) : 0 ≤ normSquare h σ x := by
  by_cases hx : σ x = 0
  · simp [normSquare, hx]
  · exact (h.pos x (σ x) hx).le

omit [VectorBundle ℂ ℂ V] [∀ x, Module ℂ (V x)] in
/-- The actual squared norm vanishes exactly at the original section zero set. -/
theorem normSquare_eq_zero (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (x : M) : normSquare h σ x = 0 ↔ σ x = 0 := by
  constructor
  · intro hz
    by_contra hx
    exact (ne_of_gt (h.pos x (σ x) hx)) hz
  · intro hx
    simp [normSquare, hx]

/-- Native arbitrary-frame coefficients, not a new scalar coordinate wrapper. -/
def FrameContract (h : LineMetric (E := E) (V := V)) : Prop :=
  ∀ (U : Set M) (_hU : IsOpen U) (e : ∀ x, V x)
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U),
    (∀ (t : ∀ x, V x),
      ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, ℂ)) ∞
        (fun x => TotalSpace.mk' ℂ x (t x)) U →
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun x => he.coeff 0 x (t x)) U ∧
      (∀ x ∈ U, t x = (he.coeff 0 x (t x)) • e x) ∧
      (∀ (tr : Trivialization ℂ (π ℂ V)) [MemTrivializationAtlas tr]
        x, x ∈ U ∩ tr.baseSet →
        (tr (TotalSpace.mk' ℂ x (e x))).2 ≠ 0 ∧
        he.coeff 0 x (t x) = (tr (TotalSpace.mk' ℂ x (t x))).2 /
          (tr (TotalSpace.mk' ℂ x (e x))).2)) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (frameWeight h e) U ∧
    (∀ (σ : HolSection (E := E) (V := V)) x, x ∈ U →
      normSquare h σ x = Real.exp (-frameWeight h e x) *
        Complex.normSq (he.coeff 0 x (σ x))) ∧
    (∀ (W : Set M) (_hW : IsOpen W) (e' : ∀ x, V x)
      (he' : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e') W),
      let b : M → ℂ := fun x => he'.coeff 0 x (e x)
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ b (U ∩ W) ∧
      (∀ x ∈ U ∩ W, b x ≠ 0 ∧ e x = b x • e' x ∧
        frameWeight h e' x = frameWeight h e x + Real.log (Complex.normSq (b x))) ∧
      (∀ (σ : HolSection (E := E) (V := V)) x, x ∈ U ∩ W →
        he'.coeff 0 x (σ x) = b x * he.coeff 0 x (σ x)))

/-- Global smoothness at the divisor and compact-complement recovery are outputs.
Compactness is requested only for the compact-support specialization. -/
def GlobalProfileContract (h : LineMetric (E := E) (V := V)) : Prop :=
  ∀ σ : HolSection (E := E) (V := V),
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (σ x)) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (normSquare h σ) ∧
    (∀ x, 0 ≤ normSquare h σ x ∧ (normSquare h σ x = 0 ↔ σ x = 0)) ∧
    IsOpen (regular σ) ∧
    (∀ k : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (globalProfile h σ k) ∧
      (∀ x, globalProfile h σ k x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (globalProfile h σ k) ⊆
        {x | Real.exp (-2 * ((k : ℝ) + 1)) ≤ normSquare h σ x} ∧
      tsupport (globalProfile h σ k) ⊆ regular σ ∧
      (∀ x, σ x = 0 → ∀ᶠ y in 𝓝 x, globalProfile h σ k y = 0)) ∧
    (∀ K : Set M, IsCompact K → K ⊆ regular σ →
      ∀ᶠ k in atTop, ∀ x ∈ K, globalProfile h σ k x = 1) ∧
    (∀ χ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => χ x * globalProfile h σ k x) ∧
        HasCompactSupport (fun x => χ x * globalProfile h σ k x) ∧
        tsupport (fun x => χ x * globalProfile h σ k x) ⊆ tsupport χ ∩ regular σ) ∧
    (IsCompact (univ : Set M) → ∀ k, HasCompactSupport (globalProfile h σ k))

/-- Actual coordinate localization of this SAME global profile. Chart data,
frame and SNC factorization are geometric inputs; every profile/energy law is produced. -/
def LocalSNCContract (h : LineMetric (E := E) (V := V)) : Prop :=
  ∀ (σ : HolSection (E := E) (V := V)) (U : Set M) (_hU : IsOpen U)
    (e : ∀ x, V x)
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (q : OpenPartialHomeomorph (Model (n + 2)) M),
    (Ω : Set (Model (n + 2))) ⊆ q.source →
    MapsTo q (Ω : Set (Model (n + 2))) U →
    ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ q Ω →
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ), (∀ i ∈ s, 0 < m i) →
  ∀ a : Model (n + 2) → ℂ,
    ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
    (∀ x ∈ (Ω : Set (Model (n + 2))),
      he.coeff 0 (q x) (σ (q x)) = SNCSectionCapacity.sectionFunction n s m a x) →
    let ψ := fun x => frameWeight h e (q x)
    let F := fun (k : ℕ) x => localCut n r hr x * globalProfile h σ k (q x)
    let err := fun (k : ℕ) x => F k x - localCut n r hr x
    ContDiffOn ℝ ∞ ψ Ω ∧
    (∀ x ∈ (Ω : Set (Model (n + 2))),
      normSquare h σ (q x) = weightedNorm (SNCSectionCapacity.sectionFunction n s m a) ψ x ∧
      (q x ∈ regular σ ↔ x ∈ (regularSet n Ω s : Set (Model (n + 2))))) ∧
    (∀ k : ℕ, F k = SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) k ∧
      ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k) ∧
      tsupport (F k) ⊆ Metric.closedBall (0 : Model (n + 2)) r ∩
        (regularSet n Ω s : Set (Model (n + 2)))) ∧
    (∀ K : Set (Model (n + 2)), IsCompact K →
      K ⊆ (regularSet n Ω s : Set (Model (n + 2))) →
      ∀ᶠ k in atTop, ∀ x ∈ K, F k x = localCut n r hr x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (v : ι → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
      (∀ τ, ContDiffOn ℝ ∞ (v τ) Ω) → (∀ τ, IsPSHOn (v τ) Ω) →
      (∀ τ x, x ∈ Metric.closedBall 0 R → |v τ x| ≤ A) →
    ∀ g : ι → LocalMetric (n + 1) (regularSet n Ω s),
      (∀ τ, Hermitian (g τ)) →
      (∀ τ x, x ∈ (regularSet n Ω s : Set (Model (n + 2))) →
        fundamentalForm (g τ) x = ddC (v τ) x) →
      let D := regularSet n Ω s
      (∀ (τ : ι) (k : ℕ),
        Integrable (fun x : D => err k x ^ 2) (physicalMeasure (g τ)) ∧
        Integrable (fun x : D => physicalEnergy (g τ) (err k) x) (physicalMeasure (g τ)) ∧
        IntegrableOn (fun x : D => physicalEnergy (g τ) (F k) x)
          (UniformCrossingCapacity.innerRegion n Ω s r) (physicalMeasure (g τ)) ∧
        (∫ x : D, err k x ^ 2 ∂physicalMeasure (g τ)) ≤ C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
        (∫ x : D, physicalEnergy (g τ) (err k) x ∂physicalMeasure (g τ)) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
        (∫ x : D in UniformCrossingCapacity.innerRegion n Ω s r,
          physicalEnergy (g τ) (F k) x ∂physicalMeasure (g τ)) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ τ : ι,
        (∫ x : D, err k x ^ 2 ∂physicalMeasure (g τ)) < ε ∧
        (∫ x : D, physicalEnergy (g τ) (err k) x ∂physicalMeasure (g τ)) < ε ∧
        (∫ x : D in UniformCrossingCapacity.innerRegion n Ω s r,
          physicalEnergy (g τ) (F k) x ∂physicalMeasure (g τ)) < ε)

/-- Scoped native family. The real bundle structure is the SAME atlas (and is
supplied by BundleRestrictionContract); smooth real base structure is explicit.
No canonical line bundle, SNC resolution or global physical transport is constructed. -/
def NativeContract : Prop :=
  IsScalarTower ℝ ℂ E →
  IsManifold 𝓘(ℂ, E) ∞ M → IsManifold 𝓘(ℝ, E) ∞ M →
  (∀ x, IsScalarTower ℝ ℂ (V x)) →
  (∀ x, IsTopologicalAddGroup (V x)) → (∀ x, ContinuousConstSMul ℝ (V x)) →
  ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E) →
  ∀ h : LineMetric (E := E) (V := V), IsHermitian h →
    FrameContract h ∧ GlobalProfileContract h ∧ LocalSNCContract h

variable [IsScalarTower ℝ ℂ E]

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V] in
/-- A complex smooth section is real smooth in the original total-space atlas. -/
theorem contMDiffOn_section_real {U : Set M} {t : ∀ x, V x}
    (ht : ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (t x)) U) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (t x)) U := by
  intro x hx
  have h := ht x hx
  rw [Bundle.contMDiffWithinAt_section] at h ⊢
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V] in
/-- Real smoothness of the original native holomorphic section. -/
theorem contMDiff_section_real (σ : HolSection (E := E) (V := V)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (σ x)) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_section_real σ.contMDiff.contMDiffOn

variable [∀ x, IsScalarTower ℝ ℂ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Smoothness of the actual squared Hermitian norm. -/
theorem contMDiff_normSquare (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (normSquare h σ) := by
  let : ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, E) := contMDiffVectorBundle_real V
  intro x
  have hs := contMDiff_section_real σ x
  have hh := (h.contMDiff x).clm_bundle_apply₂ (F₁ := ℂ) (F₂ := ℂ) hs hs
  rw [contMDiffAt_totalSpace] at hh
  exact hh.2


omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V] [IsScalarTower ℝ ℂ E]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The global profile has its literal unit-interval bound everywhere. -/
theorem globalProfile_mem_Icc (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) (x : M) :
    globalProfile h σ k x ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hz : normSquare h σ x = 0
  · simp [globalProfile, hz]
  · simpa [globalProfile, hz] using
      Analysis.CutoffProfile.mem_Icc (-Real.log (normSquare h σ x) / ((k : ℝ) + 1))

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V] [IsScalarTower ℝ ℂ E]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Below the actual positive norm threshold, the single profile is zero. -/
theorem globalProfile_eq_zero_of_small (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) (x : M)
    (hx : normSquare h σ x < Real.exp (-2 * ((k : ℝ) + 1))) : globalProfile h σ k x = 0 := by
  classical
  by_cases hz : normSquare h σ x = 0
  · simp [globalProfile, hz]
  rw [globalProfile, ite_eq_right hz]
  apply Analysis.CutoffProfile.zero_of_two_le
  have hp : 0 < normSquare h σ x := lt_of_le_of_ne (normSquare_nonneg h σ x) (Ne.symm hz)
  have hl := (Real.log_lt_iff_lt_exp hp).mpr hx
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
  linarith

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The global profile vanishes on an actual neighborhood of every section zero. -/
theorem globalProfile_eventually_zero (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) {x : M} (hx : σ x = 0) :
    globalProfile h σ k =ᶠ[𝓝 x] 0 := by
  have hh : normSquare h σ x < Real.exp (-2 * ((k : ℝ) + 1)) := by
    rw [(normSquare_eq_zero h σ x).mpr hx]
    exact Real.exp_pos _
  filter_upwards [(contMDiff_normSquare h σ).continuous.continuousAt.eventually
    (gt_mem_nhds hh)] with y hy
  exact globalProfile_eq_zero_of_small h σ k y hy

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The single global squared-norm profile is genuinely smooth across its divisor. -/
theorem contMDiff_globalProfile (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (globalProfile h σ k) := by
  classical
  intro x
  by_cases hz : normSquare h σ x = 0
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (globalProfile_eventually_zero h σ k ((normSquare_eq_zero h σ x).mp hz))
  · have hq := contMDiff_normSquare h σ x
    have hl := ((Real.contDiffAt_log.mpr hz).comp_contMDiffAt hq).neg.div_const ((k : ℝ) + 1)
    apply (Analysis.CutoffProfile.contDiff.comp_contMDiffAt hl).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.eventually_ne hz] with y hy
    simp only [globalProfile, ite_eq_right hy, Function.comp_apply]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The support is bounded away from the zero section by the exact profile threshold. -/
theorem globalProfile_tsupport (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) :
    tsupport (globalProfile h σ k) ⊆ {x | Real.exp (-2 * ((k : ℝ) + 1)) ≤ normSquare h σ x} := by
  apply closure_minimal ?_ (isClosed_le continuous_const (contMDiff_normSquare h σ).continuous)
  intro x hx
  by_contra hh
  exact hx (globalProfile_eq_zero_of_small h σ k x (lt_of_not_ge hh))

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Every profile support lies in the original nonvanishing locus. -/
theorem globalProfile_tsupport_regular (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (k : ℕ) :
    tsupport (globalProfile h σ k) ⊆ regular σ := by
  intro x hx hz
  have hh := globalProfile_tsupport h σ k hx
  change Real.exp (-2 * ((k : ℝ) + 1)) ≤ normSquare h σ x at hh
  rw [(normSquare_eq_zero h σ x).mpr hz] at hh
  exact (not_le_of_gt (Real.exp_pos _)) hh

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The actual section nonvanishing locus is open. -/
theorem isOpen_regular (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) : IsOpen (regular σ) := by
  have he : regular σ = {x | normSquare h σ x ≠ 0} := by
    ext x
    exact not_congr (normSquare_eq_zero h σ x).symm
  rw [he]
  exact isOpen_ne.preimage (contMDiff_normSquare h σ).continuous

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The global single profile recovers one uniformly on compact regular subsets. -/
theorem globalProfile_eventually_eq_on_compact (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) {K : Set M} (hK : IsCompact K)
    (hKr : K ⊆ regular σ) : ∀ᶠ k in atTop, ∀ x ∈ K, globalProfile h σ k x = 1 := by
  classical
  have hn (x : M) (hx : x ∈ K) : normSquare h σ x ≠ 0 :=
    mt (normSquare_eq_zero h σ x).mp (hKr hx)
  have hl : ContinuousOn (fun x => -Real.log (normSquare h σ x)) K := by
    intro x hx
    exact ((Real.continuousAt_log (hn x hx)).comp
      (contMDiff_normSquare h σ).continuous.continuousAt).neg.continuousWithinAt
  obtain ⟨A, hA⟩ := hK.bddAbove_image hl
  obtain ⟨N, hN⟩ := exists_nat_gt A
  filter_upwards [eventually_ge_atTop N] with k hk x hx
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hb : -Real.log (normSquare h σ x) ≤ (k : ℝ) + 1 :=
    (hA (mem_image_of_mem _ hx)).trans (by linarith)
  rw [globalProfile, ite_eq_right (hn x hx)]
  exact Analysis.CutoffProfile.one_of_le_one
    ((div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr (by simpa using hb))

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Multiplying by a compact smooth localization preserves the regular support. -/
theorem globalProfile_mul (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (k : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => χ x * globalProfile h σ k x) ∧
    HasCompactSupport (fun x => χ x * globalProfile h σ k x) ∧
    tsupport (fun x => χ x * globalProfile h σ k x) ⊆ tsupport χ ∩ regular σ := by
  refine ⟨hχ.mul (contMDiff_globalProfile h σ k), hc.mul_right, ?_⟩
  intro x hx
  exact ⟨tsupport_mul_subset_left hx,
    globalProfile_tsupport_regular h σ k (tsupport_mul_subset_right hx)⟩

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V] [IsScalarTower ℝ ℂ E]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- On a compact ambient manifold the same global profile has compact support. -/
theorem globalProfile_hasCompactSupport (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (hM : IsCompact (univ : Set M)) (k : ℕ) :
    HasCompactSupport (globalProfile h σ k) :=
  hM.of_isClosed_subset isClosed_closure (subset_univ _)

omit [NormedSpace ℂ E] [VectorBundle ℂ ℂ V] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [IsScalarTower ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Hermitian invariance makes a vector orthogonal to its complex rotation. -/
theorem inner_I_right (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (x : M) (v : V x) : h.inner x v (Complex.I • v) = 0 := by
  have hi := hh x v (Complex.I • v)
  simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg] at hi
  rw [h.symm x] at hi
  linarith

omit [NormedSpace ℂ E] [VectorBundle ℂ ℂ V]
  [IsScalarTower ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The native real Hermitian metric scales by the actual complex squared norm. -/
theorem inner_complex_smul (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (x : M) (a : ℂ) (v : V x) :
    h.inner x (a • v) (a • v) = Complex.normSq a * h.inner x v v := by
  have ha : a • v = a.re • v + a.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [add_smul, mul_smul]
    congr 1
    · exact (RCLike.real_smul_eq_coe_smul (K := ℂ) a.re v).symm
    · exact (RCLike.real_smul_eq_coe_smul (K := ℂ) a.im (Complex.I • v)).symm
  rw [ha]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [inner_I_right h hh x v, h.symm x (Complex.I • v) v, inner_I_right h hh x v,
    hh x v v]
  simp only [Complex.normSq_apply]
  ring

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The actual frame squared norm is real smooth on its original frame domain. -/
theorem contMDiffOn_frame_norm (h : LineMetric (E := E) (V := V)) {U : Set M}
    {e : ∀ x, V x} (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (e x) (e x)) U := by
  let : ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, E) := contMDiffVectorBundle_real V
  have hs := contMDiffOn_section_real (he.contMDiffOn 0)
  intro x hx
  have hh := (h.contMDiff x).contMDiffWithinAt.clm_bundle_apply₂
    (F₁ := ℂ) (F₂ := ℂ) (hs x hx) (hs x hx)
  rw [contMDiffWithinAt_totalSpace] at hh
  exact hh.2

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Smoothness of the actual negative logarithmic weight of an arbitrary native frame. -/
theorem contMDiffOn_frameWeight (h : LineMetric (E := E) (V := V)) {U : Set M}
    {e : ∀ x, V x} (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (frameWeight h e) U := by
  intro x hx
  have hp := h.pos x (e x) (frame_ne_zero he hx)
  exact ((Real.contDiffAt_log.mpr hp.ne').comp_contMDiffWithinAt
    (f := fun y => h.inner y (e y) (e y)) (contMDiffOn_frame_norm h he x hx)).neg

omit [VectorBundle ℂ ℂ V] [IsScalarTower ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The actual norm is the frame weight times the squared native coefficient. -/
theorem normSquare_frame (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    {U : Set M} {e : ∀ x, V x}
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (σ : HolSection (E := E) (V := V)) {x : M} (hx : x ∈ U) :
    normSquare h σ x = Real.exp (-frameWeight h e x) *
      Complex.normSq (he.coeff 0 x (σ x)) := by
  unfold normSquare frameWeight
  rw [neg_neg, Real.exp_log (h.pos x (e x) (frame_ne_zero he hx))]
  conv_lhs => rw [frame_coeff_smul he (fun x => σ x) hx]
  exact (inner_complex_smul h hh x _ _).trans (mul_comm _ _)

omit [VectorBundle ℂ ℂ V] [IsScalarTower ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Actual nonzero frame transition and its plus-log Hermitian weight transformation. -/
theorem frame_transition (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    {U W : Set M} {e e' : ∀ x, V x}
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (he' : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e') W)
    {x : M} (hx : x ∈ U ∩ W) :
    he'.coeff 0 x (e x) ≠ 0 ∧ e x = he'.coeff 0 x (e x) • e' x ∧
    frameWeight h e' x = frameWeight h e x + Real.log (Complex.normSq (he'.coeff 0 x (e x))) := by
  have heq := frame_coeff_smul he' e hx.2
  have hn : he'.coeff 0 x (e x) ≠ 0 := by
    intro hz
    apply frame_ne_zero he hx.1
    simpa only [hz, zero_smul] using heq
  refine ⟨hn, heq, ?_⟩
  have hnorm : h.inner x (e x) (e x) =
      Complex.normSq (he'.coeff 0 x (e x)) * h.inner x (e' x) (e' x) := by
    conv_lhs => rw [heq]
    exact inner_complex_smul h hh x _ _
  unfold frameWeight
  rw [hnorm, Real.log_mul (Complex.normSq_pos.mpr hn).ne'
    (h.pos x (e' x) (frame_ne_zero he' hx.2)).ne']
  ring

omit [∀ x, Module ℝ (V x)] [NormedSpace ℝ E] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [IsScalarTower ℝ ℂ E] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The same native section coefficient transforms by the actual frame transition. -/
theorem frame_coeff_transition {U W : Set M} {e e' : ∀ x, V x}
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (he' : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e') W)
    (σ : HolSection (E := E) (V := V)) {x : M} (hx : x ∈ U ∩ W) :
    he'.coeff 0 x (σ x) = he'.coeff 0 x (e x) * he.coeff 0 x (σ x) := by
  conv_lhs => rw [frame_coeff_smul he (fun x => σ x) hx.1]
  rw [map_smul, smul_eq_mul, mul_comm]

omit [∀ x, Module ℝ (V x)] [NormedSpace ℝ E] [VectorBundle ℝ ℂ V] [IsScalarTower ℝ ℂ E]
  [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Holomorphic regularity of the genuine transition between arbitrary local frames. -/
theorem contMDiffOn_frame_transition {U W : Set M} (hU : IsOpen U) (hW : IsOpen W)
    {e e' : ∀ x, V x}
    (he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e) U)
    (he' : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => e') W) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun x => he'.coeff 0 x (e x)) (U ∩ W) := by
  have hf := contMDiffOn_frame_coeff (hU.inter hW) (he'.mono inter_subset_right) e
    ((he.contMDiffOn 0).mono inter_subset_left)
  apply hf.congr
  intro x hx
  simp only [IsLocalFrameOn.coeff, dite_eq_left hx, dite_eq_left hx.2]
  rfl

/-- Complete native arbitrary-frame coefficient, norm and transition laws. -/
theorem frame_contract (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h) :
    FrameContract h := by
  intro U hU e he
  refine ⟨?_, contMDiffOn_frameWeight h he, ?_, ?_⟩
  · intro t ht
    exact ⟨contMDiffOn_frame_coeff hU he t ht, fun _ hx => frame_coeff_smul he t hx,
      fun tr _ _ hx => frame_coeff_quotient he t tr hx⟩
  · exact fun σ _ hx => normSquare_frame h hh he σ hx
  · intro W hW e' he'
    exact ⟨contMDiffOn_frame_transition hU hW he he',
      fun _ hx => frame_transition h hh he he' hx,
      fun σ _ hx => frame_coeff_transition he he' σ hx⟩

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Complete global single-profile smoothness, support and recovery laws. -/
theorem global_profile_contract (h : LineMetric (E := E) (V := V)) :
    GlobalProfileContract h := by
  intro σ
  refine ⟨contMDiff_section_real σ, contMDiff_normSquare h σ,
    fun x => ⟨normSquare_nonneg h σ x, normSquare_eq_zero h σ x⟩,
    isOpen_regular h σ, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨contMDiff_globalProfile h σ k, globalProfile_mem_Icc h σ k,
      globalProfile_tsupport h σ k, globalProfile_tsupport_regular h σ k,
      fun _ hx => globalProfile_eventually_zero h σ k hx⟩
  · exact fun _ hK hKr => globalProfile_eventually_eq_on_compact h σ hK hKr
  · exact fun χ hχ hc k => globalProfile_mul h σ χ hχ hc k
  · exact fun hM k => globalProfile_hasCompactSupport h σ hM k

/-- The same global squared-norm profile has the approved local SNC capacity. -/
theorem local_snc_contract (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h) :
    LocalSNCContract h := by
  intro σ U _hU e he n r R hr hrR hR Ω q _hqsource hqU hq hb s m hm a ha hne hc
  let ψ : Model (n + 2) → ℝ := fun x => frameWeight h e (q x)
  let F : ℕ → Model (n + 2) → ℝ :=
    fun k x => localCut n r hr x * globalProfile h σ k (q x)
  have hψ : ContDiffOn ℝ ∞ ψ Ω :=
    ((contMDiffOn_frameWeight h he).comp (contMDiffOn_restrict_scalars hq) hqU).contDiffOn
  have hn (x : Model (n + 2)) (hx : x ∈ Ω) :
      normSquare h σ (q x) = weightedNorm (SNCSectionCapacity.sectionFunction n s m a) ψ x := by
    rw [normSquare_frame h hh he σ (hqU hx), hc x hx]
    rfl
  have hreg (x : Model (n + 2)) (hx : x ∈ Ω) :
      q x ∈ regular σ ↔ x ∈ (regularSet n Ω s : Set (Model (n + 2))) := by
    have hhx : σ (q x) = 0 ↔ SNCSectionCapacity.sectionFunction n s m a x = 0 := by
      rw [← normSquare_eq_zero h σ (q x), hn x hx, weightedNorm_eq_zero]
    exact (not_congr hhx).trans
      (SNCSectionCapacity.sectionFunction_ne_zero_iff Ω s m hm hx (hne x hx))
  have hs : tsupport (localCut n r hr) ⊆ (Ω : Set (Model (n + 2))) := by
    rw [(localCut n r hr).tsupport_eq]
    exact (Metric.closedBall_subset_closedBall hrR.le).trans hb
  have hF (k : ℕ) : F k = SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) k := by
    funext x
    by_cases hx : x ∈ (Ω : Set (Model (n + 2)))
    · simp only [F, globalProfile, SNCSectionCapacity.sectionCut, divisorCut,
        divisorProfile, logLimit, hn x hx, weightedNorm_eq_zero]
    · have hz : localCut n r hr x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))
      simp only [F, SNCSectionCapacity.sectionCut, divisorCut, hz, zero_mul]
  refine ⟨hψ, fun x hx => ⟨hn x hx, hreg x hx⟩, ?_, ?_, ?_⟩
  · intro k
    refine ⟨hF k, ?_, ?_, ?_⟩
    · change ContDiff ℝ ∞ (F k)
      rw [hF k]
      exact SNCSectionCapacity.sectionCut_contDiff s m ha hψ (localCut n r hr).contDiff hs k
    · change HasCompactSupport (F k)
      rw [hF k]
      exact (SNCSectionCapacity.sectionCut_support s m hm ha hne hψ
        (localCut n r hr).hasCompactSupport hs k).1
    · have ht := (SNCSectionCapacity.sectionCut_support s m hm ha hne hψ
        (localCut n r hr).hasCompactSupport hs k).2
      rw [← hF k, (localCut n r hr).tsupport_eq] at ht
      exact ht
  · intro K hK hKr
    have ht := SNCSectionCapacity.sectionCut_eventually_eq_on_compact s m hm ha hne hψ
      (localCut n r hr) hK hKr
    filter_upwards [ht] with k hk x hx
    exact congrFun (hF k) x |>.trans (hk x hx)
  · obtain ⟨C, hC, hCap⟩ := SNCSectionCapacity.physical_family
      n r R hr hrR hR Ω hb s m hm a ψ ha hne hψ
    refine ⟨C, hC, ?_⟩
    intro ι v A hA hv hp hA' g hg hw
    have hz := hCap ι v A hA hv hp hA' g hg hw
    have heq : F = SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) := funext hF
    change (∀ τ k, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
    have herr : SNCSectionCapacity.sectionError n s m a ψ r hr =
        fun k x => F k x - localCut n r hr x := by
      funext k x
      exact congrArg (fun z => z - localCut n r hr x) (congrFun (hF k) x).symm
    simpa only [herr, ← heq] using hz

omit [IsScalarTower ℝ ℂ E] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The complete native original-atlas family under its seven explicit geometric antecedents. -/
theorem native_contract : NativeContract (E := E) (V := V) := by
  intro _ _ _ _ _ _ _ h hh
  exact ⟨frame_contract h hh, global_profile_contract h, local_snc_contract h hh⟩

end NativeLine

end DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
