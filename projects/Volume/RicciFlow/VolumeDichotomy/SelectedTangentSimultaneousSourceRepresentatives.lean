/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceVolumeAtAllRadii

/-! # A single sequence of retained source times represents the whole tangent slice -/
noncomputable section
open Set Filter Metric MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.SelectedInteriorTangentSlices
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q full hb z T scale)

/-- Source rows and times are chosen once for the entire target slice. All target points
then have source representatives in those rows. The intrinsic distances between every
pair of representatives converge in the same comparison, and each representative family
retains positive heat mass and a fourth-power ball-volume bound. -/
theorem exists_common_rows_representing_whole_slice
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)
    (diverges : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (ric : ∀ φ : (closedLimitStrictPast Q full).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ DifferentialGeometry.Geometry.Curvature.ricciTensor (φ.metric t) x v v)
    (A : InteriorReferenceChart Q full hb) :
    ∃ (κ : ℕ → ℕ) (_ : StrictMono κ)
      (point : T.flow.Slice ⟨S.time, S.mem_times none⟩ →
        (n : ℕ) → (S.normalized hint (κ n)).model.M),
      (∀ p, ∃ P : S.SourceCentersWithVolume hint p, P.rows = κ ∧ HEq P.point (point p)) ∧
      ∀ p q, Tendsto (fun n => riemannianEDistOf (S.normalized hint (κ n)).model.metric
        (point p n) (point q n)) atTop (𝓝 (edist p q)) := by
  have window : Icc S.time S.time ⊆ Iic (0 : ℝ) := by
    intro r hr
    exact hr.2.trans S.negative.le
  obtain ⟨m,hm⟩ := eventually_atTop.mp (S.convergence S.time S.time window).2.1
  let κ (n : ℕ) := n+m
  have mono : StrictMono κ := fun _ _ lt => Nat.add_lt_add_right lt m
  let C := S.correspondence.reindex (Option.map κ)
  have ht : ∀ o, S.time ∈ C.times o := by
    rintro (_ | n)
    · exact ((hm m le_rfl).2 ⟨mem_singleton S.time,le_rfl,le_rfl⟩).2
    · exact ((hm (κ n) (Nat.le_add_left m n)).2 ⟨mem_singleton S.time,le_rfl,le_rfl⟩).1
  let μ (o : Option ℕ) := (S.family (o.map κ)).conjugate.probability
    ⟨S.time,C.subset_domain o (ht o)⟩
  have conv := (S.convergence.comp_strictMono mono).strictlyConvergesWithin_probability ht
    (mem_singleton S.time)
  choose xs approaches using fun p => C.exists_tendsto_embedding_of_strictlyConvergesWithin
    ht μ conv (T.fullSupport _) p
  let point (p : T.flow.Slice ⟨S.time,S.mem_times none⟩) (n : ℕ) :=
    (S.normalized hint (κ n)).identify.symm (xs p n)
  have hit p n : (S.normalized hint (κ n)).identify (point p n) = xs p n :=
    (S.normalized hint (κ n)).identify.apply_symm_apply _
  have tend p : Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
      ((S.normalized hint (κ n)).identify (point p n))) atTop
        (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩ p)) := by
    simp only [hit]
    exact approaches p
  let pack (p : T.flow.Slice ⟨S.time,S.mem_times none⟩) : S.SourceCentersWithVolume hint p :=
    ⟨κ,mono,ht,point p,tend p,S.positive_retained_ball_mass_of_converging_centers hint p
      κ mono ht (point p) (tend p),S.source_ball_lower_through_length_scale_of_retained_centers
        hint diverges conc ric A p κ mono ht (point p) (tend p)⟩
  refine ⟨κ,mono,point,fun p => ⟨pack p,rfl,HEq.rfl⟩,?_⟩
  intro p q
  have pair := (tend p).edist (tend q)
  have source (n : ℕ) := (S.correspondence.isometry_embedding (some (κ n))
    ⟨S.time,ht (some n)⟩).edist_eq
    ((S.normalized hint (κ n)).identify (point p n))
    ((S.normalized hint (κ n)).identify (point q n))
  have original (n : ℕ) := (source n).trans
    ((S.normalized hint (κ n)).edist_eq (point p n) (point q n))
  have target := (S.correspondence.isometry_embedding none ⟨S.time,ht none⟩).edist_eq p q
  apply (congrArg (fun a : ℝ≥0∞ => Tendsto (fun n => riemannianEDistOf
    (S.normalized hint (κ n)).model.metric (point p n) (point q n)) atTop (𝓝 a)) target).mp
  simpa only [original] using pair

end RicciFlow.VolumeDichotomy.SelectedInteriorTangentSlices
