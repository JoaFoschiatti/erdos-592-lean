import NodoK
import SacarK

/-!
# Verificar que los tres programas salen de un mismo horario

Se leen los códigos y la última oferta de los nodos de una tabla
verificada. Cada testigo propone las tres posiciones que corresponden
al comienzo de las tres lecturas.
-/
namespace Particion592.Nucleo

structure Menu where
  n : Nat
  claves : Nat
  idiomas : Nat

def Menu.bien (d : Menu) (A : Mundo) :=
  ∃ T : Memoria, Fiel A (Asociacion d.n T) ∧
   ∀ i<d.n, campo d.claves i=(T i).codigo ∧ campo d.idiomas i=(T i).dos

def Menu.nodo (d : Menu) (i : Nat) : Nodo :=
  ⟨campo d.claves i,0,0,campo d.idiomas i⟩

def igualesVueltas (a b : Vuelta) :=
  a.a==b.a && a.b==b.b && a.baja==b.baja && a.sale==b.sale &&
  a.exacta==b.exacta && a.p==b.p && a.q==b.q

def encaja (d : Menu) : Guion → Nat → Bool
  | .fin,i => i<d.n && (d.nodo i).tipo==0
  | .fija c s,i =>
    let a := d.nodo i
    i<d.n && a.tipo==1 && a.cota==c && encaja d s a.cola
  | .giro v s,i =>
    let a := d.nodo i
    i<d.n && a.tipo==2 && igualesVueltas a.vuelta v && encaja d s a.cola

variable {d : Menu} {T : Memoria} {A : Mundo} {i : Nat} {s : Guion}

theorem misma_vuelta {a b : Vuelta} (e : igualesVueltas a b) : a=b := by
  cases a;cases b
  simp only [igualesVueltas,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := e
  rfl

theorem encaja_bien (q : ∀ j<d.n, campo d.claves j=(T j).codigo ∧ campo d.idiomas j=(T j).dos)
    (e : encaja d s i) : Escribe d.n T s i := by
  induction s generalizing i with
  | fin =>
    simp only [encaja,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    exact ⟨e.1,by simpa only [Menu.nodo,Nodo.tipo,(q i e.1).1] using e.2⟩
  | fija c s ih =>
    simp only [encaja,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    obtain ⟨⟨⟨g,z⟩,k⟩,e⟩ := e
    simp only [Menu.nodo,Nodo.tipo,Nodo.cola,Nodo.cota,(q _ g).1] at z k e
    exact ⟨g,z,k,ih e⟩
  | giro v s ih =>
    simp only [encaja,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    obtain ⟨⟨⟨g,z⟩,k⟩,e⟩ := e
    simp only [Menu.nodo,Nodo.tipo,Nodo.cola,Nodo.vuelta,Nodo.cota,(q _ g).1] at z k e
    exact ⟨g,z,misma_vuelta k,ih e⟩

structure Inicio where
  horario : Horario
  ab : Nat
  ac : Nat
  bc : Nat

def Inicio.casa (v : Inicio) (d : Menu) :=
  v.horario.length ≤ 17 && v.horario.all Orden.valida &&
  encaja d (guion v.horario false .activo 1) v.ab &&
  encaja d (guion v.horario false .primero 1) v.ac &&
  encaja d (guion v.horario false .segundo 1) v.bc

theorem Inicio.correcto {v : Inicio} (z : Muerto A) (g : d.bien A) (e : v.casa d) :
    Plano A (campo d.idiomas v.ab) (campo d.idiomas v.ac) (campo d.idiomas v.bc) := by
  obtain ⟨T,h,q⟩ := g
  simp only [casa,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨len,p⟩,a⟩,b⟩,c⟩ := e
  have u := encaja_bien q a
  have r := encaja_bien q b
  have s := encaja_bien q c
  rw [(q _ u.cota).2,(q _ r.cota).2,(q _ s.cota).2]
  exact tres_ofertas z h p len ⟨_,u,rfl⟩ ⟨_,r,rfl⟩ ⟨_,s,rfl⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Inicio.correcto
