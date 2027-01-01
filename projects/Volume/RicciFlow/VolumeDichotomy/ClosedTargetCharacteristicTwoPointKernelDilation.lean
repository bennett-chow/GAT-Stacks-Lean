/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalTwoPointHeatDilation
import RicciFlow.VolumeDichotomy.ClosedOriginalExtractedSmoothLocusTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Target flow interface for the accepted two-point heat identity -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The heat identity is indexed only by the fixed target flow, atlas and field. -/
def TargetCharacteristicTwoPointKernelDilation
    {I : Set ℝ} (M : MetricFlow.{u} I) (A : Set M.RegularChart) (n : ℕ)
    (Z : (p : CoveredRegularSpacetime M A n) →
      TangentSpace (coveredSpacetimeModel n) p) : Prop :=
    let X := CoveredRegularSpacetime M A n
    ∀ (x p : X), CoveredSpacetime.clock x < CoveredSpacetime.clock p →
      ∀ r : ℝ, 0 < r →
        r * CoveredSpacetime.clock x - CoveredSpacetime.clock x ∈
          maximalIntegralCurveInterval Z x →
        r * CoveredSpacetime.clock p - CoveredSpacetime.clock p ∈
          maximalIntegralCurveInterval Z p →
        M.regularPartHeatKernel (CoveredRegularSpacetime.nativePoint p).val
          (CoveredRegularSpacetime.nativePoint x).val =
        r ^ 2 * M.regularPartHeatKernel
          (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Z p
            (r * CoveredSpacetime.clock p - CoveredSpacetime.clock p))).val
          (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Z x
            (r * CoveredSpacetime.clock x - CoveredSpacetime.clock x))).val

/-- Bind the analytical theorem to a predicate on its unchanged target data. -/
theorem original_target_characteristic_two_point_kernel_dilation
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart)
    (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    (∀ z : X, (CoveredRegularSpacetime.nativePoint z).val ∈ P.originalOpenSmoothLocus full conc) →
    ∀ (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2)),
      TargetCharacteristicTwoPointKernelDilation R.flow A n Z := by
  intro R ord n X J c F allSmooth Z smooth unit field
  exact P.original_maximal_characteristic_two_point_heat_dilation
    vanish good dim full conc A W allSmooth Z smooth unit field

/-- The native endpoint identity uses only fixed target data and prescribed partial paths. -/
def TargetNativeTwoPointKernelDilation
    {I : Set ℝ} (M : MetricFlow.{u} I) (A : Set M.RegularChart) (n : ℕ)
    (T : Set ℝ) (V : (s : T) → Opens (SliceManifold M s n))
    (emb : (s : T) → V s → CoveredRegularSpacetime M A n)
    (Z : (p : CoveredRegularSpacetime M A n) →
      TangentSpace (coveredSpacetimeModel n) p)
    (U : (s a : T) → Opens (V s)) (y : (s a : T) → U s a → V a) : Prop :=
    ∀ (s t a b : T), s < t → (a : ℝ) * t = s * b →
      ∀ (v : V t) (w : V b),
        (b : ℝ) - t ∈ maximalIntegralCurveInterval Z (emb t v) →
        emb b w = maximalIntegralCurve Z (emb t v) ((b : ℝ) - t) →
        ∀ z : U s a,
          M.regularPartHeatKernel (v.val : M.regularPart)
            (z.val.val : M.regularPart) =
          ((a : ℝ) / s) ^ 2 * M.regularPartHeatKernel (w.val : M.regularPart)
            ((y s a z).val : M.regularPart)

/-- Reindex the target kernel identity along the given native endpoints. -/
theorem target_native_two_point_kernel_dilation
    {I : Set ℝ} (M : MetricFlow.{u} I) (A : Set M.RegularChart) (n : ℕ)
    (T : Set ℝ) (V : (s : T) → Opens (SliceManifold M s n))
    (emb : (s : T) → V s → CoveredRegularSpacetime M A n)
    (Z : (p : CoveredRegularSpacetime M A n) →
      TangentSpace (coveredSpacetimeModel n) p)
    (U : (s a : T) → Opens (V s)) (y : (s a : T) → U s a → V a)
    (negative : ∀ s : T, (s : ℝ) < 0)
    (point : ∀ s z, CoveredRegularSpacetime.nativePoint (emb s z) = (z.val : M.regularPart))
    (path : ∀ s a (z : U s a),
      (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb s z.val) ∧
      emb a (y s a z) = maximalIntegralCurve Z (emb s z.val) ((a : ℝ) - s))
    (raw : TargetCharacteristicTwoPointKernelDilation M A n Z) :
    TargetNativeTwoPointKernelDilation M A n T V emb Z U y := by
  unfold TargetNativeTwoPointKernelDilation
  have clock (r : T) (z : V r) : CoveredSpacetime.clock (emb r z) = (r : ℝ) :=
    (congrArg (fun q : M.regularPart => (q.val.time : ℝ)) (point r z)).trans
      (SliceManifold.time_val z.val)
  intro s t a b prior ratio v w alivePole endpointPole z
  have nonzero : (s : ℝ) ≠ 0 := ne_of_lt (negative s)
  have scaleA : ((a : ℝ) / s) * s = a := div_mul_cancel₀ _ nonzero
  have scaleB : ((a : ℝ) / s) * t = b := by
    field_simp [nonzero]
    nlinarith [ratio]
  have positive : 0 < (a : ℝ) / s := div_pos_of_neg_of_neg (negative a) (negative s)
  have aliveSource : ((a : ℝ) / s) * CoveredSpacetime.clock (emb s z.val) -
      CoveredSpacetime.clock (emb s z.val) ∈
        maximalIntegralCurveInterval Z (emb s z.val) := by
    rw [clock, scaleA]
    exact (path s a z).1
  have alivePole' : ((a : ℝ) / s) * CoveredSpacetime.clock (emb t v) -
      CoveredSpacetime.clock (emb t v) ∈
        maximalIntegralCurveInterval Z (emb t v) := by
    rw [clock, scaleB]
    exact alivePole
  have earlier : CoveredSpacetime.clock (emb s z.val) <
      CoveredSpacetime.clock (emb t v) := by
    rw [clock, clock]
    exact prior
  have ordinary := raw (emb s z.val) (emb t v) earlier
    ((a : ℝ) / s) positive aliveSource alivePole'
  rw [clock t v, clock s z.val, scaleA, scaleB] at ordinary
  rw [← (path s a z).2, ← endpointPole] at ordinary
  simpa only [point] using ordinary

/-- Smooth coverage is a predicate on the fixed target space and a specified locus. -/
def TargetNativeSmoothCover
    {I : Set ℝ} (M : MetricFlow.{u} I) (A : Set M.RegularChart) (n : ℕ)
    (B : Set M.SpaceTime) : Prop :=
    ∀ z : CoveredRegularSpacetime M A n, (CoveredRegularSpacetime.nativePoint z).val ∈ B

/-- Exact chart images transfer native coverage through an inclusion of loci. -/
theorem target_native_smooth_cover_of_chart_image_subset
    {I : Set ℝ} (M : MetricFlow.{u} I) {α : Type*} (C : α → M.RegularChart) (n : ℕ)
    (B : Set M.SpaceTime) (within : (⋃ i, range (C i).toSpaceTime) ⊆ B) :
    TargetNativeSmoothCover M (range C) n B := by
  unfold TargetNativeSmoothCover
  intro z
  apply within
  obtain ⟨φ, ⟨i, rfl⟩, _hn, p, rfl⟩ :=
    CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  exact mem_iUnion.mpr ⟨i, ⟨(p.2, ⟨p.1, (interior_subset p.1.property).1⟩), rfl⟩⟩

/-- The analytical field hypotheses are kept on one fixed target manifold. -/
def TargetCharacteristicFieldData
    {I : Set ℝ} (M : MetricFlow.{u} I) (A : Set M.RegularChart) (n : ℕ)
    [IsManifold (coveredSpacetimeModel n) ∞ (CoveredRegularSpacetime M A n)]
    (F : CoveredRegularSpacetime M A n → ℝ)
    (Z : (p : CoveredRegularSpacetime M A n) →
      TangentSpace (coveredSpacetimeModel n) p) : Prop :=
    let X := CoveredRegularSpacetime M A n
    let J := coveredSpacetimeModel n
    ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) ∧
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) ∧
      ∀ (φ : M.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1, -gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1, y))) p.2)

/-- Both inputs and output retain their fixed target predicate heads. -/
theorem original_target_kernel_of_covered_field
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart)
    (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    TargetNativeSmoothCover R.flow A n (P.originalOpenSmoothLocus full conc) →
    ∀ (Z : (p : X) → TangentSpace J p),
      TargetCharacteristicFieldData R.flow A n F Z →
      TargetCharacteristicTwoPointKernelDilation R.flow A n Z := by
  intro R ord n X J c F cover Z data
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  exact P.original_target_characteristic_two_point_kernel_dilation
    vanish good dim full conc A W cover Z data.1 data.2.1 data.2.2

private theorem selected_target_row_tests (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    {ε : ℕ → ℝ} (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let D := P.subsequence τ monoτ.tendsto_atTop
    ∀ᶠ k in atTop, D.rowAlmostSelfsimilar k 0 (D.pole k) (ε (τ k)) 1 := by
  intro D
  exact monoτ.tendsto_atTop.eventually good

/-- Move the whole coverage predicate on the unchanged target before supplying a field. -/
private theorem selected_target_cover
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart) (n : ℕ) :
    TargetNativeSmoothCover (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow A n
      (P.originalSelectedSmoothLocus full conc τ) →
    TargetNativeSmoothCover (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow A n
      ((P.subsequence τ monoτ.tendsto_atTop).originalOpenSmoothLocus full conc) := by
  intro covered
  exact (congrArg
    (TargetNativeSmoothCover (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow A n)
    (P.originalOpenSmoothLocus_subsequence full conc τ monoτ).symm).mp covered

private theorem selected_target_analytical_application
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart)
    (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    TargetNativeSmoothCover R.flow A n
      ((P.subsequence τ monoτ.tendsto_atTop).originalOpenSmoothLocus full conc) →
    ∀ (Z : (p : X) → TangentSpace J p),
      TargetCharacteristicFieldData R.flow A n F Z →
      TargetCharacteristicTwoPointKernelDilation R.flow A n Z := by
  intro R ord n X J c F cover Z data
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  exact (P.subsequence τ monoτ.tendsto_atTop).original_target_kernel_of_covered_field
    (vanish.comp monoτ.tendsto_atTop) (P.selected_target_row_tests τ monoτ good)
    dim full conc A W cover Z data

/-- Transfer the complete target predicates before evaluating a native endpoint. -/
theorem original_selected_target_characteristic_two_point_kernel_dilation
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart)
    (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    TargetNativeSmoothCover R.flow A n (P.originalSelectedSmoothLocus full conc τ) →
    ∀ (Z : (p : X) → TangentSpace J p),
      TargetCharacteristicFieldData R.flow A n F Z →
      TargetCharacteristicTwoPointKernelDilation R.flow A n Z := by
  intro R ord n X J c F selected Z data
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  exact P.selected_target_analytical_application vanish good dim full conc τ monoτ A W
    (P.selected_target_cover full conc τ monoτ A n selected) Z data

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
