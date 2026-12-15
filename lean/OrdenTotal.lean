import Clasificacion

/-!
# La pregunta también para el ordinal de partida arbitrario

Para un ordinal positivo que no es una potencia de ω, se separan
dos intervalos propios. Dentro de cada intervalo se pintan las
parejas rojas y entre ellos se pintan azules.
-/
noncomputable section
open Ordinal Cardinal Set
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w
variable {α a b : O.{w}}

private theorem mayor (f : O.{w} → O.{w}) (h : ∀ i j, i<j → j<α → f i < f j)
    (l : b ≤ f 0) (x : O.{w}) (hx : x<α) : b+x ≤ f x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases u : x=0
    · simpa only [u,add_zero] using l
    by_contra! eq
    obtain ⟨y,hy,g⟩ := (Ordinal.lt_add_iff u).mp eq
    exact (h y x hy hx).not_ge (g.trans (ih y hy (hy.trans hx)))

theorem dos_intervalos (bpos : 0<b) (le : b≤a) : Falla (a+b) := by
  have pa := bpos.trans_le le
  have q := lt_add_of_pos_right a bpos
  refine ⟨fun i j => i<a ∧ a≤j,?_,?_⟩
  · exact fun _ _ _ _ _ _ x _ y => y.1.not_ge x.2
  rintro S inc ⟨f,h,k⟩
  have v : f 0 < a := by
    by_contra! e
    have t := le.trans_lt q
    exact (inc (h b t) : f b<a+b).not_ge (mayor f k e b t)
  have u : a ≤ f a := by simpa using mayor f k zero_le a q
  exact ⟨f 0,h _ (pa.trans q),f a,h a q,k 0 a pa q,v,u⟩

def OrdenCandidato (α : Ordinal.{w}) : Prop :=
  α=0 ∨ ∃ β : Ordinal.{w}, α=ω^β ∧ Candidato β

theorem necesario_orden {α : Ordinal.{w}} (num : α.card ≤ ℵ₀) (no : ¬OrdenCandidato α) :
    Falla α := by
  have p : α≠0 := fun h => no (.inl h)
  rcases Anclaje.quitar α p with ⟨β,rfl⟩ | ⟨a,ξ,rfl,q⟩
  · exact negativo_global ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)
      (fun t => no (.inr ⟨β,rfl,t⟩))
  exact dos_intervalos (opow_pos _ omega0_pos) q

end Particion592.Rangos

namespace Particion592.Modelos

theorem todos_los_ordenes (clasico : HastaDos) (locales : Transferencia)
    (α : Ord) (num : α.card ≤ ℵ₀) : Particion α ↔ Rangos.OrdenCandidato α := by
  constructor
  · intro h
    by_contra no
    exact (Rangos.necesario_orden num no).negacion h
  rintro (rfl|⟨β,rfl,q⟩)
  · intro R B _
    exact .inl ⟨∅,by simp,by simp⟩
  exact (clasificacion clasico locales _
    ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)).mpr q

end Particion592.Modelos

#print axioms Particion592.Rangos.necesario_orden
#print axioms Particion592.Modelos.todos_los_ordenes
