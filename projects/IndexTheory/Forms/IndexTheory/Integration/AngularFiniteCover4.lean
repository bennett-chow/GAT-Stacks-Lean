import IndexTheory.Geometry.AngularFormNaturality
import IndexTheory.Geometry.AngularFieldHomotopy
import IndexTheory.Integration.FiniteCoverTopForm

/-! # Angular integration through actual oriented finite covers -/
noncomputable section
open Bundle Manifold Set Module DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E4 × E4) - finrank ℝ ℝ) → ℝ)
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- Actual smooth unit fields over the same base map have the same angular
integral when their pointwise metric pairing is positive. -/
theorem integral_four_eq_of_base_eq_inner_pos
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (u v : C^∞⟮𝓡 3, P; SModel, MetricUnitTangent g⟯)
    (hbase : ∀ x, base (u x) = base (v x))
    (hpair : ∀ x, 0 < g.inner (base (u x)) (vec (u x)) (vec (v x)))
    (gP : SmoothRiemannianMetric (𝓡 3) P) (oP : ManifoldOrientation (𝓡 3) P 3) :
    integralTopForm gP oP (DifferentialForm.pullback u u.contMDiff (four g o)) =
      integralTopForm gP oP (DifferentialForm.pullback v v.contMDiff (four g o)) := by
  let q := (projection g).comp u
  let V : (x : P) → TangentSpace (𝓡 4) (q x) := fun x => vec (u x)
  let W : (x : P) → TangentSpace (𝓡 4) (q x) := fun x => vec (v x)
  have hV : ContMDiff (𝓡 3) (𝓡 4).tangent ∞
      (fun x => (⟨q x,V x⟩ : TangentBundle (𝓡 4) M)) :=
    (MetricUnitTangent.contMDiff_iff g u).mp u.contMDiff
  have he : (fun x => (⟨q x,W x⟩ : TangentBundle (𝓡 4) M)) =
      (fun x => (MetricUnitTangent.inclusion g) (v x)) := by
    funext x
    exact TotalSpace.ext (hbase x) (heq_of_eq rfl)
  have hW : ContMDiff (𝓡 3) (𝓡 4).tangent ∞
      (fun x => (⟨q x,W x⟩ : TangentBundle (𝓡 4) M)) := by
    rw [he]
    exact (MetricUnitTangent.contMDiff_iff g v).mp v.contMDiff
  have hi := integral_four_normalizeAlong_eq_of_inner_pos g o q V W hV hW hpair gP oP
  dsimp only at hi
  have hu : normalizeAlong g q V hV (fun x hv => (ne_of_gt (hpair x)) (by
      change vec (u x) = 0 at hv
      erw [hv,map_zero,zero_apply])) = u := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    change (⟨base (u x),(Real.sqrt (g.inner (base (u x)) (vec (u x)) (vec (u x))))⁻¹ •
      vec (u x)⟩ : TangentBundle (𝓡 4) M) = (u x).val
    have hunit : g.inner (base (u x)) (vec (u x)) (vec (u x)) = 1 := (u x).property
    erw [hunit,Real.sqrt_one,inv_one,one_smul]
    rfl
  have hv : normalizeAlong g q W hW (fun x hw => (ne_of_gt (hpair x)) (by
      change vec (v x) = 0 at hw
      erw [hw,map_zero])) = v := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    change (⟨base (u x),(Real.sqrt (g.inner (base (u x)) (vec (v x)) (vec (v x))))⁻¹ •
      vec (v x)⟩ : TangentBundle (𝓡 4) M) = (v x).val
    have hunit : g.inner (base (v x)) (vec (v x)) (vec (v x)) = 1 := (v x).property
    erw [hbase x,hunit,Real.sqrt_one,inv_one,one_smul]
    rfl
  simpa only [hu,hv] using hi

variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
  {N : Type} [TopologicalSpace N] [ChartedSpace E4 N]
  [IsManifold (𝓡 4) ∞ N] [T2Space N]

/-- Angular integration descends through the actual finite cover when the
lifted unit field pairs positively with the supplied downstairs field.
The pairing permits replacement by an actual outward normal in applications. -/
theorem integral_four_finiteCover_of_inner_pos
    (g : SmoothRiemannianMetric (𝓡 4) N) {f : M → N}
    (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f)
    (oM : ManifoldOrientation (𝓡 4) M 4) (oN : ManifoldOrientation (𝓡 4) N 4)
    (hfpos : ∀ x, Orientation.map (Fin 4)
      (hf.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (f x))
    (gP : SmoothRiemannianMetric (𝓡 3) P) (gQ : SmoothRiemannianMetric (𝓡 3) Q)
    (oP : ManifoldOrientation (𝓡 3) P 3) (oQ : ManifoldOrientation (𝓡 3) Q 3)
    (c : C^∞⟮𝓡 3,P;𝓡 3,Q⟯) (hc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ c)
    (hcpos : ∀ x, Orientation.map (Fin 3)
      (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oP.orientation x) =
        oQ.orientation (c x)) (k : ℕ)
    (hcard : ∀ y : Q, {x : P | c x = y}.encard = (k : ℕ∞))
    (u : C^∞⟮𝓡 3,P;SModel,MetricUnitTangent (localPullMetric g f hf)⟯)
    (v : C^∞⟮𝓡 3,Q;SModel,MetricUnitTangent g⟯)
    (hbase : ∀ x, f (base (u x)) = base (v (c x)))
    (hpair : ∀ x, 0 < g.inner (f (base (u x)))
      (mfderiv (𝓡 4) (𝓡 4) f (base (u x)) (vec (u x))) (vec (v (c x)))) :
    integralTopForm gP oP (DifferentialForm.pullback u u.contMDiff
      (four (localPullMetric g f hf) oM)) =
      (k : ℝ) * integralTopForm gQ oQ (DifferentialForm.pullback v v.contMDiff (four g oN)) := by
  let T := mapLocalIsometry (localPullMetric g f hf) g hf (localPullMetric_inner g f hf)
  have hnat : DifferentialForm.pullback (T.comp u) (T.comp u).contMDiff (four g oN) =
      DifferentialForm.pullback u u.contMDiff (four (localPullMetric g f hf) oM) :=
    (DifferentialForm.pullback_comp u u.contMDiff T T.contMDiff (four g oN)).trans
      (congrArg (DifferentialForm.pullback u u.contMDiff)
        (pullback_four_localPullMetric g hf oM oN hfpos))
  rw [← hnat]
  rw [integral_four_eq_of_base_eq_inner_pos g oN (T.comp u) (v.comp c) hbase hpair gP oP]
  have he := DifferentialForm.pullback_comp c c.contMDiff v v.contMDiff (four g oN)
  change DifferentialForm.pullback (v.comp c) (v.comp c).contMDiff (four g oN) = _ at he
  rw [he]
  exact integralTopForm_pullback_finiteCover gP gQ hc oP oQ hcpos k hcard
    (DifferentialForm.pullback v v.contMDiff (four g oN))

end IndexTheory.AngularForm
