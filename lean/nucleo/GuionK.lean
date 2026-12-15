import GirosK
import Recetas

/-!
# Un mismo guion abstracto para las tres lecturas del perfil

Cada instrucción especifica los dos techos en el orden de turno actual,
quién emite la doble y si se ha cubierto ya el siguiente máximo.
-/
namespace Particion592.Nucleo
open Reflejo Verificador

structure Orden where
  u : Nat
  v : Nat
  primero : Bool
  entrega : Bool

abbrev Horario := List Orden

def Orden.valida (x : Orden) := 0<x.u && x.u≤4 && 0<x.v && x.v≤4
def Orden.tope (x : Orden) (a b : Actor) : Cota :=
  fun j => if j=a then x.u else if j=b then x.v else 4

def Orden.pendiente (x : Orden) := if x.primero then x.v else x.u
def Orden.emite (x : Orden) := if x.primero then x.u else x.v

def Orden.turno (x : Orden) (h : Nat) (g : Bool) : Vuelta :=
  ⟨x.u,x.v,h,x.primero,g,
    x.u<4 && (x.primero || x.entrega), x.v<4 && (!x.primero || x.entrega)⟩

def programa : Horario → Actor → Actor → Actor → Perfil
  | [],_,_,_ => .fin
  | x::t,a,b,c =>
    if x.primero then .izq (x.tope a b) x.entrega (programa t b c a)
    else .der (x.tope a b) x.entrega (programa t a c b)

/-- En el paso de espera la cota baja la verifica el primer símbolo
del giro siguiente. En el remate se lee necesariamente un cuatro. -/
def guion : Horario → Bool → Papel → Nat → Guion
  | [],_,.activo,_ | [],_,.primero,_ => .fija 4 .fin
  | [],_,.segundo,_ => .fin
  | x::t,g,.activo,h => .giro (x.turno h g) (guion t x.entrega .primero 1)
  | x::t,_,.primero,_ =>
    if x.primero then .fija x.u (guion t x.entrega .segundo 1)
    else guion t x.entrega .activo x.u
  | x::t,_,.segundo,_ =>
    if x.primero then guion t x.entrega .activo x.v
    else .fija x.v (guion t x.entrega .segundo 1)

variable {a b c : Actor} {x : Orden} {t : Horario} {p : Cota} {l : List Nat}
    {g : Bool} {h : Nat}

theorem ordenes (t : Horario) (a b c : Actor) :
    (programa t a b c).numero=t.length+1 := by
  induction t generalizing a b c with
  | nil => rfl
  | cons x t ih =>
    rw [programa];split <;> simp [Perfil.numero,ih]

theorem bien (e : t.all Orden.valida) (a b c : Actor) : (programa t a b c).valido := by
  induction t generalizing a b c with
  | nil => trivial
  | cons x t ih =>
    obtain ⟨k,u⟩ := Bool.and_eq_true_iff.mp (List.all_cons.trans e)
    simp only [Orden.valida,Bool.and_eq_true,decide_eq_true_eq] at k
    have g : ∀ j, 1≤x.tope a b j ∧ x.tope a b j≤4 := by
      intro j
      unfold Orden.tope
      split <;> first | omega | split <;> omega
    rw [programa]
    split <;> exact ⟨g,ih u _ _ _⟩

theorem pendiente (e : Lee (guion t g .activo h) l) (u : h≤4) :
    ∃ k s, l=k::s ∧ h≤k ∧ (g=true → k=4 ∨ k=h) := by
  cases t with
  | nil =>
    rw [guion] at e
    cases e with
    | fija w z =>
      cases z
      rcases w with rfl|rfl <;> exact ⟨_,_,rfl,u,fun _ => .inl rfl⟩
  | cons x t =>
    rw [guion] at e
    exact primera e u

private theorem alcanzaA {z : Diario} (r : p a=x.u) (u : x.u≤4)
    (e : (x.turno h g).p=true → alcanza p a z) (k : x.primero || x.entrega) :
    alcanza p a z := by
  by_cases f : x.u=4
  · exact .inl (r.trans f)
  exact e (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega : x.u<4),k⟩)

private theorem alcanzaB {z : Diario} (r : p b=x.v) (u : x.v≤4)
    (e : (x.turno h g).q=true → alcanza p b z) (k : !x.primero || x.entrega) :
    alcanza p b z := by
  by_cases f : x.v=4
  · exact .inl (r.trans f)
  exact e (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega : x.v<4),k⟩)

def cinta (a b c : Actor) : Papel → List Nat → Diario
  | .activo => trazar a b
  | .primero => trazar a c
  | .segundo => trazar b c

theorem realiza (d : Distintos a b c) (ok : t.all Orden.valida) (j : Papel)
    (e : Lee (guion t g j h) l) :
    lector (programa t a b c) a b c g j (cinta a b c j l) := by
  induction t generalizing a b c g h j l with
  | nil =>
    cases j with
    | activo | primero =>
      rw [guion] at e
      cases e with
      | fija w z =>
        cases z
        rcases w with rfl|rfl <;> rfl
    | segundo =>
      rw [guion] at e
      cases e
      rfl
  | cons x t ih =>
    obtain ⟨o,u⟩ := Bool.and_eq_true_iff.mp (List.all_cons.trans ok)
    simp only [Orden.valida,Bool.and_eq_true,decide_eq_true_eq] at o
    have a1 : x.tope a b a=x.u := by simp [Orden.tope]
    have b1 : x.tope a b b=x.v := by simp [Orden.tope,d.ab.symm]
    by_cases f : x.primero
    · rw [programa,ite_eq_left f,lector]
      cases j with
      | activo =>
        rw [guion] at e
        have k : Cabe (x.turno h g).sale a b a b := by simp [Cabe,Orden.turno,f]
        obtain ⟨z,r,l1,s,v,p,q,y⟩ := recorre e a1 b1 k
        refine ⟨z,trazar b a r,l1,s,v,alcanzaA a1 (by omega) p (by simp [f]),?_,
          ih d.ciclo u .primero y⟩
        exact fun flag => alcanzaB b1 (by omega) q (by simp [flag])
      | primero =>
        rw [guion,ite_eq_left f] at e
        cases e with
        | fija w z =>
          exact ⟨_,_,rfl,w.imp_right (fun m => m.trans a1.symm),ih d.ciclo u .segundo z⟩
      | segundo =>
        rw [guion,ite_eq_left f] at e
        obtain ⟨k,r,rfl,m,eq⟩ := pendiente e (by omega)
        exact ⟨k,trazar c b r,rfl,by omega,
          fun flag => (eq flag).imp_right (fun a => a.trans b1.symm),ih d.ciclo u .activo e⟩
    have y : Distintos a c b := d.giro.ciclo
    rw [programa,ite_eq_right f,lector]
    cases j with
    | activo =>
      rw [guion] at e
      have k : Cabe (x.turno h g).sale a b b a := by simp [Cabe,Orden.turno,f]
      obtain ⟨z,r,l1,s,v,p,q,e1⟩ := recorre e a1 b1 k
      refine ⟨z,trazar a b r,l1,s,v,alcanzaB b1 (by omega) q (by simp [f]),?_,
        ih y u .primero e1⟩
      exact fun flag => alcanzaA a1 (by omega) p (by simp [flag])
    | primero =>
      rw [guion,ite_eq_right f] at e
      obtain ⟨k,r,rfl,m,eq⟩ := pendiente e (by omega)
      exact ⟨k,trazar c a r,rfl,by omega,
        fun flag => (eq flag).imp_right (fun a => a.trans a1.symm),ih y u .activo e⟩
    | segundo =>
      rw [guion,ite_eq_right f] at e
      cases e with
      | fija w z =>
        exact ⟨_,_,rfl,w.imp_right (fun m => m.trans b1.symm),ih y u .segundo z⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.realiza
