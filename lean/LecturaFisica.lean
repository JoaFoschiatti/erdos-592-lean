import Reflejo

/-!
# De la lectura por máximos al registro por tramos

La lectura distingue el valor acumulado desde el último cierre de la
pareja y el símbolo que se está esperando en esa pareja. En cada paso
se puede cerrar el símbolo o acumular una altura para un paso posterior.
-/

namespace Particion592.Reflejo
variable {l q s t : Diario} {x y : Actor} {u v h k : Nat}

theorem Reduce.inicio (a : Accion) (r : Reduce s t) : Reduce (a::s) (a::t) := by
  induction r with
  | quieto => exact .quieto _
  | unir p v h k l _ ih => exact .unir (a::p) v h k l ih

inductive LeePar : Nat → Diario → Diario → Prop where
  | fin : LeePar 0 [] []
  | sigue {x : Actor} {u h k : Nat} {s t : Diario} : 0<h →
      LeePar (max u h) s ((x,k)::t) → LeePar u ((x,h)::s) ((x,k)::t)
  | cierra {x : Actor} {u h k : Nat} {s t : Diario} :
      (k=4 ∨ max u h=k) → LeePar 0 s t → LeePar u ((x,h)::s) ((x,k)::t)

def inicio : Nat → Diario → Diario → Diario
  | 0,_,s => s
  | _+1,[],s => s
  | u+1,(x,_)::_,s => (x,u+1)::s

private theorem unir_pendiente
    (r : Reduce ((x,max u h)::s) l) :
    Reduce (inicio u ((x,k)::t) ((x,h)::s)) l := by
  cases u with
  | zero => simpa [inicio] using r
  | succ u => exact .unir [] x _ h s r

theorem LeePar.recuperar (g : LeePar u s t) :
    ∃ l, Reduce (inicio u t s) l ∧ Representa l t := by
  induction g with
  | fin => exact ⟨[],.quieto _,.fin⟩
  | @sigue a u h k s t pos _ ih =>
    obtain ⟨l,r,v⟩ := ih
    have e : inicio (max u h) ((a,k)::t) s = (a,max u h)::s := by
      cases eq : max u h with
      | zero => omega
      | succ => rfl
    rw [e] at r
    exact ⟨l,unir_pendiente r,v⟩
  | @cierra a u h k s t fin _ ih =>
    obtain ⟨l,r,v⟩ := ih
    exact ⟨(a,max u h)::l,unir_pendiente (r.inicio _),.paso fin v⟩

theorem LeePar.vista {w : List Nat}
    (h : LeePar 0 (observar x y s) t) (ha : alterna x y t)
    (m : t.map Prod.snd=[4,4]++w++[4,4]) : vista x y w s := by
  obtain ⟨l,hl,g⟩ := h.recuperar
  exact ⟨l,t,hl,g,ha,m⟩

end Particion592.Reflejo
#print axioms Particion592.Reflejo.LeePar.vista
