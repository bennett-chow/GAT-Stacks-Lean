import IndexTheory.Geometry.CompactProductCollarAssembly
import IndexTheory.Geometry.ALECanonicalTruncationClass
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-!
# Transport of `∫ L₁` along an isometric, orientation-preserving partial diffeomorphism

For `j : M ⇢ N` (four-manifolds) with `j^* g_N = g` and `j_* o = o_N` on `j.source`:
* `metricSignatureDensity4_partialIsometry`: `L₁(g_N, o_N)(j x) = L₁(g, o)(x)`;
* `setIntegral_image_partialIsometry`: `∫_{j(A)} L₁(g_N, o_N) = ∫_A L₁(g, o)` for measurable
  `A ⊆ j.source`.
-/

noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N] [T2Space N]

/-- **Naturality of the signature density** under an isometric, orientation-preserving partial
diffeomorphism. -/
theorem metricSignatureDensity4_partialIsometry (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    (g : SmoothRiemannianMetric (𝓡 4) M) (gN : SmoothRiemannianMetric (𝓡 4) N)
    (o : ManifoldOrientation (𝓡 4) M 4) (oN : ManifoldOrientation (𝓡 4) N 4)
    (hiso : ∀ x ∈ j.source, ∀ v w : TangentSpace (𝓡 4) x,
      gN.inner (j x) (mfderiv (𝓡 4) (𝓡 4) j x v) (mfderiv (𝓡 4) (𝓡 4) j x w) = g.inner x v w)
    {x : M} (hx : x ∈ j.source)
    (hor : Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x)) :
    metricSignatureDensity4 gN oN (j x) = metricSignatureDensity4 g o x := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  let A := (j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hA : ∀ v, A v = mfderiv (𝓡 4) (𝓡 4) j x v := fun v => rfl
  let b' : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (j x)) := b.map A.toLinearEquiv
  have hb' : ∀ i, b' i = mfderiv (𝓡 4) (𝓡 4) j x (b i) := fun i => hA (b i)
  have hON' : ∀ i k, gN.inner (j x) (b' i) (b' k) = if i = k then 1 else 0 := by
    intro i k
    rw [hb', hb', hiso x hx]
    exact hON i k
  have hpos' : b'.orientation = oN.orientation (j x) := by
    rw [← hor, ← hpos]
    exact (b.orientation_map A.toLinearEquiv)
  rw [metricSignatureDensity4_eq_weyl_norm gN oN (j x) b' hON' hpos',
    metricSignatureDensity4_eq_weyl_norm g o x b hON hpos]
  let S : TopologicalSpace.Opens M := ⟨j.source, j.open_source⟩
  have hfS : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (fun q : S => j q) :=
    isLocalDiffeomorph_restrict_open S (fun y => j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ y.2)
  have hpull : localPullMetric gN (fun q : S => j q) hfS = g.restrictOpen S := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner, mfderiv_restrict_open]
    exact hiso q.1 q.2 v w
  have hrm : ∀ a b c d : TangentSpace (𝓡 4) x,
      metricRm04StandardAt gN (j x) (mfderiv (𝓡 4) (𝓡 4) j x a) (mfderiv (𝓡 4) (𝓡 4) j x b)
        (mfderiv (𝓡 4) (𝓡 4) j x c) (mfderiv (𝓡 4) (𝓡 4) j x d) =
      metricRm04StandardAt g x a b c d := by
    intro a b c d
    have h1 := Geometry.Curvature.metricRm04StandardAt_localPullMetric gN (fun q : S => j q) hfS
      (⟨x, hx⟩ : S) a b c d
    have h2 := Geometry.Curvature.metricRm04StandardAt_restrictOpen g S (⟨x, hx⟩ : S) a b c d
    rw [hpull, h2] at h1
    simp only [mfderiv_restrict_open] at h1
    have hv : ∀ v : TangentSpace (𝓡 4) x,
        mfderiv (𝓡 4) (𝓡 4) (Subtype.val : S → M) (⟨x, hx⟩ : S) v = v :=
      fun v => mfderiv_subtype_val_apply S (⟨x, hx⟩ : S) v
    rw [hv, hv, hv, hv] at h1
    exact h1.symm
  have hf : MetricCurvature4.frameTensor gN (j x) b' = MetricCurvature4.frameTensor g x b := by
    funext i k l m
    unfold MetricCurvature4.frameTensor
    have := hrm (b l) (b m) (b k) (b i)
    simp only [metricRm04StandardAt_apply] at this
    rw [hb', hb', hb', hb']
    exact this
  have hc : MetricCurvature4.coefficients gN (j x) b' = MetricCurvature4.coefficients g x b := by
    unfold MetricCurvature4.coefficients
    rw [hf]
  rw [hc]

section Integral

variable [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- **Change of variables along an isometric partial diffeomorphism.** -/
theorem setIntegral_image_partialIsometry (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    (g : SmoothRiemannianMetric (𝓡 4) M) (gN : SmoothRiemannianMetric (𝓡 4) N)
    (hiso : ∀ x ∈ j.source, ∀ v w : TangentSpace (𝓡 4) x,
      gN.inner (j x) (mfderiv (𝓡 4) (𝓡 4) j x v) (mfderiv (𝓡 4) (𝓡 4) j x w) = g.inner x v w)
    {A : Set M} (hAs : A ⊆ j.source) (F : N → ℝ) :
    let _ : MeasurableSpace M := borel M
    let _ : MeasurableSpace N := borel N
    ∫ y in j '' A, F y ∂riemannianVolumeMeasure (𝓡 4) N gN =
      ∫ x in A, F (j x) ∂riemannianVolumeMeasure (𝓡 4) M g := by
  intro _ _
  have : BorelSpace M := ⟨rfl⟩
  have : BorelSpace N := ⟨rfl⟩
  let S : TopologicalSpace.Opens M := ⟨j.source, j.open_source⟩
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) S.isOpen)
  let f : S → N := fun q => j q
  have hfS : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f :=
    isLocalDiffeomorph_restrict_open S (fun y => j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ y.2)
  have hinj : Function.Injective f := fun p q hpq =>
    Subtype.ext (j.toPartialEquiv.injOn p.2 q.2 hpq)
  have hmet : ∀ (q : S) (v w : TangentSpace (𝓡 4) q),
      (g.restrictOpen S).inner q v w =
        gN.inner (f q) (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w) := by
    intro q v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change _ = gN.inner (j q) (mfderiv (𝓡 4) (𝓡 4) (fun y : S => j y) q v)
      (mfderiv (𝓡 4) (𝓡 4) (fun y : S => j y) q w)
    rw [mfderiv_restrict_open]
    exact (hiso q.1 q.2 v w).symm
  let B : Set S := Subtype.val ⁻¹' A
  have hfB : f '' B = j '' A := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAs hx⟩, hx, rfl⟩
  have hmap := Geometry.Measure.riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    (g.restrictOpen S) gN f hfS hinj hmet B
  have hfemb : MeasurableEmbedding f :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hfS.contMDiff.continuous hinj
      hfS.isOpenMap).measurableEmbedding
  have hval : MeasurableEmbedding (Subtype.val : S → M) :=
    S.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hvol := map_riemannianVolumeMeasure_restrictOpen (I := 𝓡 4) g S
  have hrestr : Measure.map (Subtype.val : S → M)
      ((riemannianVolumeMeasure (𝓡 4) S (g.restrictOpen S)).restrict B) =
      (riemannianVolumeMeasure (𝓡 4) M g).restrict A := by
    rw [← hval.restrict_map, hvol]
    exact Measure.restrict_restrict_of_subset (t := (S : Set M)) hAs
  rw [← hfB, ← hmap, hfemb.integral_map, ← hrestr, hval.integral_map]

/-- **Transport of `∫ L₁`** along an isometric, orientation-preserving partial diffeomorphism. -/
theorem setIntegral_signatureDensity_image (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    (g : SmoothRiemannianMetric (𝓡 4) M) (gN : SmoothRiemannianMetric (𝓡 4) N)
    (o : ManifoldOrientation (𝓡 4) M 4) (oN : ManifoldOrientation (𝓡 4) N 4)
    (hiso : ∀ x ∈ j.source, ∀ v w : TangentSpace (𝓡 4) x,
      gN.inner (j x) (mfderiv (𝓡 4) (𝓡 4) j x v) (mfderiv (𝓡 4) (𝓡 4) j x w) = g.inner x v w)
    (hor : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    {A : Set M} (hA : @MeasurableSet M (borel M) A) (hAs : A ⊆ j.source) :
    let _ : MeasurableSpace M := borel M
    let _ : MeasurableSpace N := borel N
    ∫ y in j '' A, metricSignatureDensity4 gN oN y ∂riemannianVolumeMeasure (𝓡 4) N gN =
      ∫ x in A, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (𝓡 4) M g := by
  intro _ _
  rw [setIntegral_image_partialIsometry j g gN hiso hAs]
  refine setIntegral_congr_fun hA fun x hx => ?_
  exact metricSignatureDensity4_partialIsometry j g gN o oN hiso (hAs hx) (hor x (hAs hx))

end Integral

end NeckDouble

end IndexTheory
