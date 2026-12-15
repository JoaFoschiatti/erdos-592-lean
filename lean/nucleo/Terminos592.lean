import Colores592

/-!
# Lectura del criterio sobre los sumandos de Cantor

En la familia de longitud tres, la condición se puede expresar sobre los
sumandos mismos. Los ejemplos distinguen una unidad, el primer término
infinito y un punto fijo numerable.
-/
noncomputable section
open Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Erdos592
universe u

def unidad_o_epsilon (s : Ordinal.{u}) := s=1 ∨ ω^s=s
def potencia (s : Ordinal.{u}) := ∃ x : Ordinal.{u}, s=ω^x

def por_terminos (β : Ordinal.{u}) : Prop :=
  β=0 ∨ β=1 ∨ β=2 ∨ ∃ γ : Ordinal.{u}, β=ω^γ ∧
    (potencia γ ∨
     (∃ a b : Ordinal.{u}, b≤a ∧ γ=a+b ∧ potencia a ∧ potencia b) ∨
     (∃ a b c : Ordinal.{u}, b≤a ∧ c≤b ∧ γ=a+b+c ∧
       unidad_o_epsilon a ∧ unidad_o_epsilon b ∧ unidad_o_epsilon c))

theorem unidad_o_epsilon_iff (x : Ordinal.{u}) :
    unidad_o_epsilon (ω^x) ↔ x=0 ∨ ω^x=x := by
  have inc : StrictMono (fun y : Ordinal.{u} => ω^y) :=
    fun _ _ h => (opow_lt_opow_iff_right one_lt_omega0).mpr h
  unfold unidad_o_epsilon
  constructor
  · rintro (e|e)
    · exact .inl ((opow_eq_one_iff.mp e).resolve_left one_lt_omega0.ne')
    exact .inr (inc.injective e)
  rintro (rfl|e)
  · exact .inl (opow_zero _)
  exact .inr (congrArg (fun y => ω^y) e)

theorem unidad_o_epsilon.pot {s : Ordinal.{u}} (e : unidad_o_epsilon s) :
    potencia s :=
  e.elim (fun h => ⟨0,h.trans (opow_zero _).symm⟩) (fun h => ⟨s,h.symm⟩)

theorem lectura (β : Ordinal.{u}) : erdos_592.answer β ↔ por_terminos β := by
  have le {a b : Ordinal.{u}} : ω^a ≤ ω^b ↔ a≤b := opow_le_opow_iff_right one_lt_omega0
  constructor
  · rintro (e|e|⟨γ,h,g⟩)
    · exact .inl e
    · exact .inr (.inr (.inl e))
    rcases g with rfl|g
    · exact .inr (.inl (h.trans (opow_zero _)))
    refine .inr (.inr (.inr ⟨γ,h,?_⟩))
    rcases g with q|⟨x,y,f,rfl⟩|⟨x,y,z,r,t,rfl,a,b,c⟩
    · exact .inl q
    · exact .inr (.inl ⟨_,_,le.mpr f,rfl,⟨x,rfl⟩,⟨y,rfl⟩⟩)
    exact .inr (.inr ⟨_,_,_,le.mpr r,le.mpr t,rfl,(unidad_o_epsilon_iff x).mpr a,
      (unidad_o_epsilon_iff y).mpr b,(unidad_o_epsilon_iff z).mpr c⟩)
  rintro (e|e|e|⟨γ,h,g⟩)
  · exact .inl e
  · exact .inr (.inr ⟨0,e.trans (opow_zero _).symm,.inl rfl⟩)
  · exact .inr (.inl e)
  refine .inr (.inr ⟨γ,h,.inr ?_⟩)
  rcases g with q|⟨a,b,u,rfl,⟨x,rfl⟩,⟨y,rfl⟩⟩|⟨a,b,c,r,t,g,e1,e2,e3⟩
  · exact .inl q
  · exact .inr (.inl ⟨x,y,le.mp u,rfl⟩)
  obtain ⟨x,rfl⟩ := e1.pot
  obtain ⟨y,rfl⟩ := e2.pot
  obtain ⟨z,rfl⟩ := e3.pot
  exact .inr (.inr ⟨x,y,z,le.mp r,le.mp t,g,(unidad_o_epsilon_iff x).mp e1,
    (unidad_o_epsilon_iff y).mp e2,(unidad_o_epsilon_iff z).mp e3⟩)

theorem clasificacion (β : Ordinal.{u}) (h : β.card ≤ ℵ₀) :
    por_colores (ω^β) ↔ por_terminos β :=
  (enunciado_con_colores β h).trans (lectura β)

theorem tres_unidades : por_colores (ω^(ω^(3:Ordinal.{0}))) :=
  colores_de_grafos erdos592_cubo

theorem omega_mas_dos : ¬por_colores (ω^(ω^((ω : Ordinal.{0})+2))) := by
  intro h
  obtain ⟨R,B,z,r,b⟩ := Particion592.Rangos.ejemplo_omega_mas_dos
  rcases grafos_de_colores h R B z with ⟨S,t,u⟩|⟨S,t,u⟩
  · exact r S t u
  exact b S t u

theorem epsilon_mas_dos {e : Ordinal.{u}} (f : ω^e=e) (n : e.card ≤ ℵ₀) :
    por_colores (ω^(ω^(e+2))) := by
  have le : 1≤e := by
    calc
      1 = ω^(0:Ordinal.{u}) := (opow_zero _).symm
      _ ≤ ω^e := opow_le_opow_right omega0_pos zero_le
      _ = e := f
  have c : (ω^(e+2)).card≤ℵ₀ := by
    apply Particion592.Modelos.potencia_numerable
    rw [card_add,Cardinal.add_le_aleph0,card_ofNat]
    exact ⟨n,by simp⟩
  apply (clasificacion _ c).mpr
  refine .inr (.inr (.inr ⟨e+2,rfl,.inr (.inr ⟨e,1,1,le,le_rfl,?_,.inr f,
    .inl rfl,.inl rfl⟩)⟩))
  rw [add_assoc,one_add_one_eq_two]

end Erdos592

#print Erdos592.por_terminos
#check Erdos592.clasificacion
#print axioms Erdos592.clasificacion
#print axioms Erdos592.tres_unidades
#print axioms Erdos592.omega_mas_dos
#print axioms Erdos592.epsilon_mas_dos
