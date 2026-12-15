import DosSumandos
import Comprobado

/-!
# Cambio de universo para un exponente numerable

La parte positiva se construye en el universo de los conjuntos pequeños.
Todo ordinal numerable de otro universo es la imagen de uno de ellos.
Comprobamos la aritmética necesaria y el transporte por isomorfismos.
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Universos
universe u

abbrev O := Ordinal.{0}
abbrev subir (a : O) : Ordinal.{u} := Ordinal.lift.{u,0} a

theorem baja {b : Ordinal.{u}} (h : b.card ≤ ℵ₀) : ∃ a : O, subir a=b :=
  Ordinal.mem_range_lift_of_card_le (a:=ℵ₀) (by rw [Cardinal.lift_aleph0];exact h)

theorem potencia (a : O) : Ordinal.lift.{u} (ω^a)=ω^(subir a) := by
  unfold subir
  induction a using Ordinal.limitRecOn with
  | zero => rw [Ordinal.lift_zero,opow_zero,opow_zero,Ordinal.lift_one]
  | add_one a ih =>
    rw [opow_add_one,Ordinal.lift_mul,ih,Ordinal.lift_omega0,Ordinal.lift_add_one,opow_add_one]
  | limit d lim ih =>
    have l : Order.IsSuccLimit (Ordinal.lift.{u} d) := isSuccLimit_lift.mpr lim
    apply le_antisymm
    · apply le_of_forall_lt
      intro y hy
      obtain ⟨x,t,rfl⟩ := Ordinal.lt_lift_iff.mp hy
      obtain ⟨a,lt,h⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' lim).mp t
      have r := Ordinal.lift_lt.{u}.mpr h
      rw [ih a lt] at r
      exact r.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (Ordinal.lift_lt.mpr lt))
    apply le_of_forall_lt
    intro y hy
    obtain ⟨a,lt,h⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' l).mp hy
    obtain ⟨b,hb,rfl⟩ := Ordinal.lt_lift_iff.mp lt
    rw [← ih b hb] at h
    exact h.trans (Ordinal.lift_lt.mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr hb))

theorem fijo {a : O} (h : subir.{u} a=0 ∨ ω^(subir.{u} a)=subir.{u} a) :
    a=0 ∨ ω^a=a := by
  rcases h with g|g
  · exact .inl (Ordinal.lift_inj.mp (g.trans Ordinal.lift_zero.symm))
  exact .inr (Ordinal.lift_inj.mp ((potencia.{u} a).trans g))

theorem cabe {a : O} {x : Ordinal.{u}} (h : ω^x ≤ subir a) :
    ∃ z : O, subir z=x :=
  Ordinal.mem_range_lift_of_le ((right_le_opow _ one_lt_omega0).trans h)

theorem bajar_forma {g : O} (h : Rangos.Admisible (subir.{u} g)) : Rangos.Admisible g := by
  rcases h with h | ⟨x,r⟩ | ⟨x,y,le,r⟩ | ⟨x,y,z,le,lt,r,p,q,s⟩
  · exact .inl (Ordinal.lift_inj.mp (h.trans Ordinal.lift_zero.symm))
  · obtain ⟨a,rfl⟩ := cabe r.ge
    exact .inr (.inl ⟨a,Ordinal.lift_inj.mp (r.trans (potencia _).symm)⟩)
  · obtain ⟨a,rfl⟩ := cabe (le_self_add.trans r.ge)
    obtain ⟨b,rfl⟩ := cabe (le_add_self.trans r.ge)
    refine .inr (.inr (.inl ⟨a,b,Ordinal.lift_le.mp le,Ordinal.lift_inj.{u}.mp ?_⟩))
    rw [Ordinal.lift_add,potencia,potencia]
    exact r
  obtain ⟨a,rfl⟩ := cabe ((le_self_add.trans le_self_add).trans r.ge)
  obtain ⟨b,rfl⟩ := cabe ((le_add_self.trans le_self_add).trans r.ge)
  obtain ⟨c,rfl⟩ := cabe (le_add_self.trans r.ge)
  refine .inr (.inr (.inr ⟨a,b,c,Ordinal.lift_le.mp le,Ordinal.lift_le.mp lt,?_,
    fijo p,fijo q,fijo s⟩))
  apply Ordinal.lift_inj.{u}.mp
  rw [Ordinal.lift_add,Ordinal.lift_add,potencia,potencia,potencia]
  exact r

theorem bajar_candidato {a : O} (h : Rangos.Candidato (subir.{u} a)) :
    Rangos.Candidato a := by
  rcases h with h | h | ⟨g,r,t⟩
  · exact .inl (Ordinal.lift_inj.mp (h.trans Ordinal.lift_zero.symm))
  · exact .inr (.inl (Ordinal.lift_inj.mp (h.trans (Ordinal.lift_ofNat 2).symm)))
  obtain ⟨b,rfl⟩ := cabe r.ge
  exact .inr (.inr ⟨b,Ordinal.lift_inj.mp (r.trans (potencia _).symm),bajar_forma t⟩)

end Particion592.Universos
#print axioms Particion592.Universos.bajar_candidato
