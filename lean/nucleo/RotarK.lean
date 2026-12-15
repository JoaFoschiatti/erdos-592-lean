import CondicionesK

/-!
# Comprobación de los giros entre dos lecturas de un mismo turno

La cola es común a ambas posiciones. Los actores intercambian sus
techos y sus responsabilidades. El nuevo segundo actor puede haber
alcanzado su máximo en el paso que se acaba de hacer.
-/
namespace Particion592.Nucleo
variable {n i d k w x y z a b : Nat} {t s : Nodo} {r : Red}

def Nodo.clase (t : Nodo) (n k : Nat) := compararDos n 0 t.codigo k

theorem clase_fila (hi : i<n) (t : Nodo) (k : Nat) :
    (t.clase n k).testBit i ↔ (t.filaDe n i).tipo=k := by
  rw [Nodo.clase,lee_compara hi,decide_eq_true_eq]
  rfl

theorem lee_un_bit (hi : i<n) (e : donde n 1 z x y) (h : z.testBit i) :
    x.testBit i=y.testBit i := by
  have p := congrArg (fun q : Nat => q.testBit 0) (lee_donde hi e h)
  simpa only [Nat.testBit_mod_two_pow,un_digito hi,show 0<1 by decide,decide_true,
    Bool.true_and] using p

theorem lee_dos_campos (hi : i<n)
    (e : donde n w z (dig n a x) (dig n b y)) (h : z.testBit i) :
    zona a w (fila n i x)=zona b w (fila n i y) := by
  simpa only [dig,leer_bajar hi,zona] using lee_donde hi e h

def validaRotacion (n : Nat) (t s : Nodo) (p : Nat) :=
  let g := t.clase n 2
  let a := t.codigo
  let b := s.codigo
  si n g (s.clase n 2) &&
  donde n 14 g (dig n 12 a) (dig n 12 b) &&
  donde n 2 g (dig n 4 a) (dig n 2 b) &&
  donde n 2 g (dig n 2 a) (dig n 4 b) &&
  si n g (compararDos n 6 b 0) &&
  donde n 1 g (dig n 8 b) (neg n (dig n 8 a)) &&
  si n g (neg n (dig n 9 b)) &&
  donde n 1 g (dig n 10 b) (dig n 11 a) &&
  donde n 1 g (dig n 11 b) p

theorem rotado (hi : i<n) (e : validaRotacion n t s x)
    (p : (t.filaDe n i).tipo=2) :
    (s.filaDe n i).tipo=2 ∧
    (s.filaDe n i).vuelta=(t.filaDe n i).vuelta.otra (x.testBit i) ∧
    (s.filaDe n i).cola=(t.filaDe n i).cola := by
  simp only [validaRotacion,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c,h⟩,u⟩,v⟩,w⟩,a⟩,b⟩,f⟩,g⟩ := e
  have l := (clase_fila hi t 2).mpr p
  refine ⟨(clase_fila hi s 2).mp (lee_si hi c l),?_,(lee_dos_campos hi h l).symm⟩
  have k1 := lee_dos_campos hi u l
  have k2 := lee_dos_campos hi v l
  have k3 := lee_si hi w l
  rw [lee_compara hi,decide_eq_true_eq] at k3
  have b1 := lee_un_bit hi a l
  have b2 := lee_si hi b l
  have b3 := lee_un_bit hi f l
  have b4 := lee_un_bit hi g l
  simp only [lee_neg hi,lee_dig hi,Bool.not_eq_true'] at b1 b2 b3 b4
  simp only [Nodo.filaDe,Nodo.vuelta,Nodo.cota,Vuelta.otra,← k1,← k2,k3,b1,b2,b3,b4]

theorem existe_rotado (p : t.normal n) (q : s.normal n) (hi : i<n)
    (u : presenteEn n t s r) (e : validaRotacion n t s x)
    (h : (t.filaDe n i).tipo=2) :
    GiraA n (t.filaDe n) (t.filaDe n i) (s.filaDe n i) (x.testBit i) := by
  obtain ⟨j,hj,g⟩ := presente_en p q hi u
  exact ⟨j,hj,g,rotado hi e h⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.existe_rotado
