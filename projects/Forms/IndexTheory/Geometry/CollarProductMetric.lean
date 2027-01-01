import IndexTheory.Geometry.CollarForms
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

/-!
# The product metric on a collar

For a Riemannian manifold `(Y, h)`, the metric `h + dt²` on `Y × ℝ` as a smooth Riemannian metric,
with `⟨v, w⟩ = h(v₁, w₁) + v₂ w₂`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section ProductMetric
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Y] [T2Space Y] in
private theorem c5_mfderiv_fst (p : Y × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst p v = (v.1 : E) := by
  rw [mfderiv_fst]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Y] [T2Space Y] in
private theorem c5_mfderiv_snd (p : Y × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd p v = (v.2 : ℝ) := by
  rw [mfderiv_snd]
  rfl

/-- A smooth section of the tangent bundle of `ℝ` has a smooth coordinate. -/
private theorem c5_contMDiff_real_coord {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    (f : N → TangentBundle 𝓘(ℝ, ℝ) ℝ) (hf : ContMDiff J 𝓘(ℝ, ℝ).tangent ∞ f) :
    ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => ((f x).2 : ℝ)) := by
  intro x
  have h := (contMDiffAt_totalSpace.mp (hf x)).2
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [trivializationAt_model_space_apply]
  rfl

/-- The inner product of the product metric `h + dt²` on `Y × ℝ`. -/
def productInner (h : SmoothRiemannianMetric I Y) (p : Y × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ :=
  DifferentialGeometry.SmoothRiemannianMetric.pullbackInner (I := I.prod 𝓘(ℝ, ℝ)) h Prod.fst p +
    (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ from
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ E ℝ)
        (ContinuousLinearMap.snd ℝ E ℝ))

omit [FiniteDimensional ℝ E] [T2Space Y] in
theorem productInner_apply (h : SmoothRiemannianMetric I Y) (p : Y × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    productInner h p v w = h.inner p.1 (v.1 : E) (w.1 : E) + v.2 * w.2 := by
  simp only [productInner, add_apply,
    SmoothRiemannianMetric.pullbackInner_apply, c5_mfderiv_fst]
  rfl

omit [FiniteDimensional ℝ E] [T2Space Y] in
theorem productInner_pos (h : SmoothRiemannianMetric I Y) (p : Y × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) (hv : v ≠ 0) : 0 < productInner h p v v := by
  rw [productInner_apply]
  by_cases h1 : (v.1 : E) = 0
  · have h2 : v.2 ≠ 0 := by
      intro h2
      exact hv (Prod.ext h1 h2)
    have hz : h.inner p.1 (v.1 : E) (v.1 : E) = 0 := by
      rw [h1]
      exact ContinuousLinearMap.map_zero₂ (h.inner p.1) 0
    rw [hz, zero_add]
    exact mul_self_pos.mpr h2
  · have := h.pos p.1 (v.1 : E) h1
    nlinarith [mul_self_nonneg v.2]

theorem contMDiff_productInner (h : SmoothRiemannianMetric I Y) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, productInner h p⟩ : Bundle.TotalSpace (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)
        (fun p : Y × ℝ => TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ]
          TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ))) := by
  have : IsManifold I 1 Y := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  apply DifferentialGeometry.Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
    (I := I.prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
    (V₂ := fun p => TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ)
  intro V
  apply DifferentialGeometry.Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
    (I := I.prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (V₂ := fun _ => ℝ)
  intro W
  have ht1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)).tangent I.tangent ∞
      (tangentMap (I.prod 𝓘(ℝ, ℝ)) I (@Prod.fst Y ℝ)) :=
    contMDiff_fst.contMDiff_tangentMap le_rfl
  have ht2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)).tangent 𝓘(ℝ, ℝ).tangent ∞
      (tangentMap (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (@Prod.snd Y ℝ)) :=
    contMDiff_snd.contMDiff_tangentMap le_rfl
  have hv := ht1.comp V.contMDiff
  have hw := ht1.comp W.contMDiff
  have hg := h.contMDiff.comp (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)) (M := Y) (N := ℝ))
  have he := ContMDiff.clm_bundle_apply₂
    (E₁ := fun b : Y => TangentSpace I b)
    (E₂ := fun b : Y => TangentSpace I b)
    (E₃ := fun _ : Y => ℝ)
    (b := @Prod.fst Y ℝ) (ψ := fun x => h.inner x.1)
    (v := fun x => mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst x (V x))
    (w := fun x => mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst x (W x)) hg hv hw
  have hs1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun x => h.inner x.1 (mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst x (V x))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst x (W x))) := by
    intro x
    have h' := he x
    rw [contMDiffAt_totalSpace] at h'
    exact h'.2
  have hs2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun x => (show ℝ from mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd x (V x)) *
        (show ℝ from mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd x (W x))) :=
    (c5_contMDiff_real_coord _ (ht2.comp V.contMDiff)).mul
      (c5_contMDiff_real_coord _ (ht2.comp W.contMDiff))
  intro x
  rw [contMDiffAt_section]
  apply ((hs1.add hs2) x).congr_of_eventuallyEq
  filter_upwards with y
  simp only [productInner, add_apply,
    SmoothRiemannianMetric.pullbackInner_apply, c5_mfderiv_snd]
  rfl

/-- **The product metric** `h + dt²` on `Y × ℝ`. -/
def productMetric (h : SmoothRiemannianMetric I Y) : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) where
  inner := productInner h
  symm p v w := by
    rw [productInner_apply, productInner_apply]
    exact congrArg₂ (· + ·) (h.symm _ _ _) (mul_comm _ _)
  pos := productInner_pos h
  isVonNBounded p := by
    let B : E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ := productInner h p
    have hp : ∀ v : E × ℝ, v ≠ 0 → 0 < B v v := productInner_pos h p
    have hc := B.isCoercive_of_posDef hp
    change Bornology.IsVonNBounded ℝ {v : E × ℝ | B v v < 1}
    exact NormedSpace.isVonNBounded_of_isBounded ℝ
      ((hc.isBounded_le 1).subset (fun v hv => show B v v ≤ 1 from le_of_lt hv))
  contMDiff := contMDiff_productInner h

theorem productMetric_inner (h : SmoothRiemannianMetric I Y) (p : Y × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    (productMetric h).inner p v w = h.inner p.1 (v.1 : E) (w.1 : E) + v.2 * w.2 :=
  productInner_apply h p v w

end Collar

end ProductMetric

end IndexTheory
