import LectorNumerico

/-!
# Lectura de una pareja mediante instrucciones de alturas

En un giro se alternan dos actores. El primero tiene techo a y el segundo
techo b. La cota baja y la bandera de igualdad se exigen solo a la primera
letra del giro. Los indicadores p y q indican qué máximos faltan.
-/
namespace Particion592.Nucleo
open Reflejo Verificador

structure Vuelta where
  a : Nat
  b : Nat
  baja : Nat
  sale : Bool
  exacta : Bool
  p : Bool
  q : Bool

def Vuelta.admite (v : Vuelta) (h : Nat) :=
  0<h ∧ h≤4 ∧ (h=4 ∨
    (v.baja≤h ∧ (v.exacta=true → h=v.baja) ∧ (h≤v.a ∨ v.exacta=true)))

def Vuelta.falla (v : Vuelta) (h : Nat) := v.p && h < v.a

def Vuelta.otra (v : Vuelta) (p : Bool) : Vuelta :=
  ⟨v.b,v.a,1,!v.sale,false,v.q,p⟩

def Vuelta.cierra (v : Vuelta) := v.sale && !v.q

inductive Guion where
  | fin
  | fija (c : Nat) (sig : Guion)
  | giro (v : Vuelta) (sig : Guion)

inductive Lee : Guion → List Nat → Prop where
  | fin : Lee .fin []
  | fija {c h : Nat} {s : Guion} {l : List Nat} : (h=4 ∨ h=c) →
      Lee s l → Lee (.fija c s) (h::l)
  | mas {v : Vuelta} {s : Guion} {h : Nat} {l : List Nat} :
      v.admite h → Lee (.giro (v.otra (v.falla h)) s) l → Lee (.giro v s) (h::l)
  | ultimo {v : Vuelta} {s : Guion} {h : Nat} {l : List Nat} :
      v.admite h → v.cierra → v.falla h=false → Lee s l → Lee (.giro v s) (h::l)

variable {v : Vuelta} {a b d o : Actor} {p : Cota} {z : Diario} {h : Nat}
    {s : Guion} {l : List Nat}

def Cabe (m : Bool) (a b d o : Actor) :=
  if m then a=d ∧ b=o else a=o ∧ b=d

private theorem permuta {m : Bool} (t : Cabe m a b d o) : Cabe (!m) b a d o := by
  cases m <;> exact And.symm t

private theorem pedir (g : v.admite h) (ha : p a=v.a) (s : Activas p false z) :
    Activas p v.exacta ((a,h)::z) := by
  apply Activas.paso g.1 g.2.1 _ s
  rw [ha]
  exact g.2.2.imp_right And.right |>.imp_right And.right

private theorem ya (ha : p a=v.a) (t : v.falla h=true → alcanza p a z) (e : v.p) :
    alcanza p a ((a,h)::z) := by
  by_cases g : v.a≤h
  · exact .inr ⟨h,List.mem_cons_self,by omega⟩
  rcases t (by simp [Vuelta.falla,e,show h<v.a by omega]) with r|⟨k,i,u⟩
  · exact .inl r
  exact .inr ⟨k,List.mem_cons_of_mem _ i,u⟩

theorem recorre (y : Lee (.giro v s) l) (ha : p a=v.a) (hb : p b=v.b)
    (m : Cabe v.sale a b d o) :
    ∃ z r, trazar a b l=z++trazar o d r ∧ Hasta d o a b z ∧ Activas p v.exacta z ∧
      (v.p=true → alcanza p a z) ∧ (v.q=true → alcanza p b z) ∧ Lee s r := by
  induction l generalizing v a b with
  | nil => cases y
  | cons h l ih =>
    cases y with
    | mas g u =>
      obtain ⟨z,r,e,t,ac,k,f,hc⟩ := ih u hb ha (permuta m)
      refine ⟨(a,h)::z,r,?_,.mas h t,pedir g ha ac,ya ha f,?_,hc⟩
      · rw [trazar,e];rfl
      intro eq
      rcases k eq with b4|⟨i,dato,bajo⟩
      · exact .inl b4
      exact .inr ⟨i,List.mem_cons_of_mem _ dato,bajo⟩
    | ultimo g fin hecho cola =>
      have ce := Bool.and_eq_true_iff.mp fin
      unfold Cabe at m
      simp only [ce.1,ite_true] at m
      obtain ⟨rfl,rfl⟩ := m
      exact ⟨[(a,h)],l,rfl,.solo h,pedir g ha .nada,ya ha (by simp [hecho]),
        fun e => False.elim (by simp [e] at ce),cola⟩

theorem primera (y : Lee (.giro v s) l) (b : v.baja≤4) :
    ∃ h t, l=h::t ∧ v.baja≤h ∧ (v.exacta=true → h=4 ∨ h=v.baja) := by
  cases y with
  | mas g _ | ultimo g _ _ _ =>
    rcases g.2.2 with e|e
    · exact ⟨_,_,rfl,by omega,fun _ => .inl e⟩
    exact ⟨_,_,rfl,e.1,fun w => .inr (e.2.1 w)⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.recorre
