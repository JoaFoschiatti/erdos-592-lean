import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg35extra : Nat := tomaNumero% "datos/P5-35.extra"
noncomputable def pg35M : Mundo := presenta baseL 35 pg35extra

private noncomputable def pg35G : Grupo := tomaGrupo% "datos/P5-35.serie"
private theorem pg35Gf0 : pg35G.t.bien pg35M.n pg35M.w := by decide +kernel
private theorem pg35Gf1 : buscar pg35M pg35G.b pg35G.mascara pg35G.t.a pg35G.d.a pg35G.a := by decide +kernel
private theorem pg35Gf2 : buscar pg35M pg35G.b pg35G.mascara pg35G.t.b pg35G.d.b pg35G.l := by decide +kernel
private theorem pg35Gf3 : buscar pg35M pg35G.b pg35G.mascara pg35G.t.c pg35G.d.c pg35G.c := by decide +kernel
private theorem pg35Gf4 : enlaza pg35M pg35G.t pg35G.d 1 pg35G.u := by decide +kernel
private theorem pg35Gf5 : enlaza pg35M pg35G.t pg35G.d 2 pg35G.v := by decide +kernel
private theorem pg35Gf6 : enlaza pg35M pg35G.t pg35G.d 3 pg35G.w := by decide +kernel
private theorem reglaspg35G : Reglas pg35M pg35G :=
  ⟨pg35Gf0,pg35Gf1,pg35Gf2,pg35Gf3,pg35Gf4,pg35Gf5,pg35Gf6⟩

private noncomputable def pg35F : Placa := tomaPlaca% "datos/P5-35.placa"
private theorem pg35Ff0 : pg35F.normal := by decide +kernel
private theorem pg35Ff1 : sinLetras pg35F.n pg35F.nodos := by decide +kernel
private theorem pg35Ff2 : pg35F.giros := by decide +kernel
private theorem pg35Ff3 : seguidas pg35F.m pg35F.nodos pg35F.cola pg35F.reforzar := by decide +kernel
private theorem pg35Ff4 : presenteEn pg35F.n pg35F.nodos pg35F.pago pg35F.acierto := by decide +kernel
private theorem pg35Ff5 : presenteEn pg35F.n pg35F.nodos pg35F.falta pg35F.fallo := by decide +kernel
private theorem pg35Ff6 : buscar pg35M pg35G.b pg35G.mascara pg35F.idiomas pg35F.destinos pg35F.busqueda := by decide +kernel
private theorem pg35Ff7 : saltos pg35M pg35F.n pg35F.nodos pg35F.falta pg35F.idiomas pg35F.destinos := by decide +kernel
private theorem pg35Ff8 : bordes pg35M.n pg35F.n pg35G.t pg35F.nodos pg35F.pago pg35F.cola := by decide +kernel
private theorem pg35Ff9 : pg35F.publica := by decide +kernel
private theorem listapg35F : Lista pg35M pg35G pg35F :=
  ⟨pg35Ff0,pg35Ff1,pg35Ff2,pg35Ff3,pg35Ff4,pg35Ff5,pg35Ff6,pg35Ff7,pg35Ff8,pg35Ff9⟩

private noncomputable def pg35T : TablaProducto := tomaProducto% "datos/P5-35.prod"
private theorem pg35Tf0 : pg35M.w=28 := by decide +kernel
private theorem pg35Tf1 : acaba pg35M.n pg35T.t := by decide +kernel
private theorem pg35Tf2 : registro pg35M.m pg35T.inicio.cant pg35T.t pg35T.inicio.datos := by decide +kernel
private theorem pg35Tf3 : indica pg35M.m pg35T.lista pg35T.inicio.control := by decide +kernel
private theorem pg35Tf4 : carga pg35M.m pg35T.lista pg35T.t pg35T.v pg35T.completar := by decide +kernel
private theorem pg35Tf5 : buscar pg35M pg35T.b pg35T.mascara pg35T.t.a pg35T.d.x pg35T.da := by decide +kernel
private theorem pg35Tf6 : buscar pg35M pg35T.b pg35T.mascara pg35T.t.b pg35T.d.y pg35T.db := by decide +kernel
private theorem pg35Tf7 : enLetra pg35M pg35T.t pg35T.d 1 pg35T.uno := by decide +kernel
private theorem pg35Tf8 : enLetra pg35M pg35T.t pg35T.d 2 pg35T.dos := by decide +kernel
private theorem pg35Tf9 : enLetra pg35M pg35T.t pg35T.d 3 pg35T.tres := by decide +kernel
private theorem pg35Tf10 : porTres pg35M pg35T.t pg35T.v pg35T.d pg35T.separador := by decide +kernel
private theorem prodpg35T : Probada pg35M pg35T :=
  ⟨pg35Tf0,pg35Tf1,pg35Tf2,pg35Tf3,pg35Tf4,pg35Tf5,pg35Tf6,pg35Tf7,pg35Tf8,pg35Tf9,pg35Tf10⟩

private noncomputable def pg35Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-35-0.ped"
private theorem okpg35Y0 : pg35Y0.todas
    (Testigo.ver columnas pg35F.carta pg35T.inicio sinGiros) := by decide +kernel

private noncomputable def pg35Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-35-1.ped"
private theorem okpg35Y1 : pg35Y1.todas
    (Testigo.ver columnas pg35F.carta pg35T.inicio sinGiros) := by decide +kernel

private noncomputable def pg35Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-35-2.ped"
private theorem okpg35Y2 : pg35Y2.todas
    (Testigo.ver columnas pg35F.carta pg35T.inicio sinGiros) := by decide +kernel

private noncomputable def pg35Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-35-3.ped"
private theorem okpg35Y3 : pg35Y3.todas
    (Testigo.ver columnas pg35F.carta pg35T.inicio sinGiros) := by decide +kernel

noncomputable def pg35Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg35Y0) (bancoP pg35Y1)) (Coleccion.rama (bancoP pg35Y2) (bancoP pg35Y3)))

theorem pg35Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg35M A 35) :
    Acredita (Excepcion A columnas) pg35Banco := by
  have a := listapg35F.menu reglaspg35G (M:=A) h
  have u := prodpg35T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg35Y0) (aceptaP z a u (no_gira _) okpg35Y1)) (acreditar (aceptaP z a u (no_gira _) okpg35Y2) (aceptaP z a u (no_gira _) okpg35Y3)))

#print axioms pg35Verificado

end Particion592.Nucleo.Caso5
