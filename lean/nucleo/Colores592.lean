import Nucleo592

/-!
# Equivalencia con la coloración formulada sin grafos

El valor falso representa el rojo y el verdadero representa el azul.
Solo se consulta c i j para i < j. Una copia roja de orden completo
se expresa directamente mediante una función estrictamente creciente.
-/
noncomputable section
open Set Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Erdos592
universe u

def por_colores (α : Ordinal.{u}) : Prop :=
  ∀ c : α.ToType → α.ToType → Bool,
    (∃ f : α.ToType → α.ToType, StrictMono f ∧
       ∀ i j, i < j → c (f i) (f j) = false) ∨
    ∃ i j k, i < j ∧ j < k ∧ c i j=true ∧ c i k=true ∧ c j k=true

variable {α : Ordinal.{u}}

private def azul (c : α.ToType → α.ToType → Bool) : SimpleGraph α.ToType where
  Adj i j := (i < j ∧ c i j=true) ∨ (j < i ∧ c j i=true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => lt_irrefl _ e.1) (fun e => lt_irrefl _ e.1)⟩

private theorem ordenar {c : α.ToType → α.ToType → Bool} {x y z : α.ToType}
    (a : (azul c).Adj x y) (b : (azul c).Adj x z) (d : (azul c).Adj y z) :
    ∃ i j k, i < j ∧ j < k ∧ c i j=true ∧ c i k=true ∧ c j k=true := by
  rcases a with ⟨x1,r⟩|⟨x1,r⟩ <;> rcases b with ⟨y1,s⟩|⟨y1,s⟩ <;>
    rcases d with ⟨z1,t⟩|⟨z1,t⟩
  · exact ⟨x,y,z,x1,z1,r,s,t⟩
  · exact ⟨x,z,y,y1,z1,s,r,t⟩
  · exact (lt_asymm y1 (x1.trans z1)).elim
  · exact ⟨z,x,y,y1,x1,s,t,r⟩
  · exact ⟨y,x,z,x1,y1,r,t,s⟩
  · exact (lt_asymm x1 (y1.trans z1)).elim
  · exact ⟨y,z,x,z1,y1,t,r,s⟩
  exact ⟨z,y,x,z1,x1,t,s,r⟩

theorem colores_de_grafos (h : OrdinalCardinalRamsey α α 3) : por_colores α := by
  intro c
  rcases h (azul c)ᶜ (azul c) isCompl_compl.symm with ⟨S,g,s⟩|⟨S,g,s⟩
  · left
    have e : typeLT α.ToType = typeLT S := (type_toType α).trans s.symm
    obtain ⟨u⟩ := Ordinal.type_eq.mp e
    have mono : StrictMono (fun i => (u i).val) := by
      intro i j hij
      exact u.map_rel_iff.mpr hij
    refine ⟨_,mono,?_⟩
    intro i j hij
    have a := g (u i).property (u j).property (mono hij).ne
    exact (Bool.not_eq_true _).mp fun b =>
      ((SimpleGraph.compl_adj _ _ _).mp a).2 (.inl ⟨mono hij,b⟩)
  right
  have f : #(ULift.{u} (Fin 3)) = #S := by simp [s]
  obtain ⟨e⟩ := Cardinal.eq.mp f
  let a : Fin 3 ≃ S := Equiv.ulift.symm.trans e
  have t (i j : Fin 3) (w : i≠j) : (azul c).Adj (a i).val (a j).val :=
    g (a i).property (a j).property (fun z => w (a.injective (Subtype.ext z)))
  exact ordenar (t 0 1 (by decide)) (t 0 2 (by decide)) (t 1 2 (by decide))

private theorem triangular {B : SimpleGraph α.ToType} {x y z : α.ToType}
    (a : B.Adj x y) (b : B.Adj x z) (d : B.Adj y z) :
    ∃ S : Set α.ToType, B.IsClique S ∧ #S=3 := by
  let f : Fin 3 → α.ToType := Fin.cases x (Fin.cases y (fun _ => z))
  have todo (i j : Fin 3) (u : i≠j) : B.Adj (f i) (f j) := by
    have e : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
    rcases e i with rfl|rfl|rfl <;> rcases e j with rfl|rfl|rfl <;>
      first | contradiction | exact a | exact b | exact d | exact a.symm | exact b.symm | exact d.symm
  have inj : Function.Injective f := by
    intro i j e
    exact Classical.byContradiction fun t => (todo _ _ t).ne e
  let F := fun i : ULift.{u} (Fin 3) => f i.down
  refine ⟨range F,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact todo i.down j.down fun eq => h (congrArg f eq)
  rw [Cardinal.mk_range_eq F (inj.comp Equiv.ulift.injective)]
  simp

theorem grafos_de_colores (h : por_colores α) : OrdinalCardinalRamsey α α 3 := by
  classical
  intro R B e
  rcases h (fun i j => decide (B.Adj i j)) with ⟨f,mono,rojo⟩|⟨x,y,z,_,_,a,b,d⟩
  · left
    let g := OrderEmbedding.ofStrictMono f mono
    refine ⟨range f,?_,?_⟩
    · have red {i j : α.ToType} (t : i < j) : R.Adj (f i) (f j) := by
        rw [← e.symm.compl_eq,SimpleGraph.compl_adj]
        exact ⟨(mono t).ne,of_decide_eq_false (rojo i j t)⟩
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      have u : i≠j := fun eq => ne (congrArg f eq)
      exact (lt_or_gt_of_ne u).elim (fun t => red t) (fun t => (red t).symm)
    have v : typeLT α.ToType = typeLT (range f) :=
      Ordinal.type_eq.mpr ⟨(OrderEmbedding.orderIso (f:=g)).toRelIsoLT⟩
    exact v.symm.trans (type_toType α)
  exact .inr (triangular (of_decide_eq_true a) (of_decide_eq_true b) (of_decide_eq_true d))

theorem enunciado_con_colores (β : Ordinal.{u}) (h : β.card ≤ ℵ₀) :
    por_colores (ω^β) ↔ erdos_592.answer β :=
  Iff.trans ⟨grafos_de_colores,colores_de_grafos⟩ (erdos_592 β h)

end Erdos592
#print Erdos592.por_colores
#check Erdos592.enunciado_con_colores
#print axioms Erdos592.enunciado_con_colores
