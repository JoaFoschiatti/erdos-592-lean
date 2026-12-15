import LocCaso14
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso14
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg6extra : Nat := tomaNumero% "datos/P14-6.extra"
noncomputable def pg6M : Mundo := presenta baseL 6 pg6extra

private noncomputable def pg6G : Grupo := tomaGrupo% "datos/P14-6.serie"
private theorem pg6Gf0 : pg6G.t.bien pg6M.n pg6M.w := by decide +kernel
private theorem pg6Gf1 : buscar pg6M pg6G.b pg6G.mascara pg6G.t.a pg6G.d.a pg6G.a := by decide +kernel
private theorem pg6Gf2 : buscar pg6M pg6G.b pg6G.mascara pg6G.t.b pg6G.d.b pg6G.l := by decide +kernel
private theorem pg6Gf3 : buscar pg6M pg6G.b pg6G.mascara pg6G.t.c pg6G.d.c pg6G.c := by decide +kernel
private theorem pg6Gf4 : enlaza pg6M pg6G.t pg6G.d 1 pg6G.u := by decide +kernel
private theorem pg6Gf5 : enlaza pg6M pg6G.t pg6G.d 2 pg6G.v := by decide +kernel
private theorem pg6Gf6 : enlaza pg6M pg6G.t pg6G.d 3 pg6G.w := by decide +kernel
private theorem reglaspg6G : Reglas pg6M pg6G :=
  ⟨pg6Gf0,pg6Gf1,pg6Gf2,pg6Gf3,pg6Gf4,pg6Gf5,pg6Gf6⟩

private noncomputable def pg6F : Placa := tomaPlaca% "datos/P14-6.placa"
private theorem pg6Ff0 : pg6F.normal := by decide +kernel
private theorem pg6Ff1 : sinLetras pg6F.n pg6F.nodos := by decide +kernel
private theorem pg6Ff2 : pg6F.giros := by decide +kernel
private theorem pg6Ff3 : seguidas pg6F.m pg6F.nodos pg6F.cola pg6F.reforzar := by decide +kernel
private theorem pg6Ff4 : presenteEn pg6F.n pg6F.nodos pg6F.pago pg6F.acierto := by decide +kernel
private theorem pg6Ff5 : presenteEn pg6F.n pg6F.nodos pg6F.falta pg6F.fallo := by decide +kernel
private theorem pg6Ff6 : buscar pg6M pg6G.b pg6G.mascara pg6F.idiomas pg6F.destinos pg6F.busqueda := by decide +kernel
private theorem pg6Ff7 : saltos pg6M pg6F.n pg6F.nodos pg6F.falta pg6F.idiomas pg6F.destinos := by decide +kernel
private theorem pg6Ff8 : bordes pg6M.n pg6F.n pg6G.t pg6F.nodos pg6F.pago pg6F.cola := by decide +kernel
private theorem pg6Ff9 : pg6F.publica := by decide +kernel
private theorem listapg6F : Lista pg6M pg6G pg6F :=
  ⟨pg6Ff0,pg6Ff1,pg6Ff2,pg6Ff3,pg6Ff4,pg6Ff5,pg6Ff6,pg6Ff7,pg6Ff8,pg6Ff9⟩

private noncomputable def pg6T : TablaProducto := tomaProducto% "datos/P14-6.prod"
private theorem pg6Tf0 : pg6M.w=28 := by decide +kernel
private theorem pg6Tf1 : acaba pg6M.n pg6T.t := by decide +kernel
private theorem pg6Tf2 : registro pg6M.m pg6T.inicio.cant pg6T.t pg6T.inicio.datos := by decide +kernel
private theorem pg6Tf3 : indica pg6M.m pg6T.lista pg6T.inicio.control := by decide +kernel
private theorem pg6Tf4 : carga pg6M.m pg6T.lista pg6T.t pg6T.v pg6T.completar := by decide +kernel
private theorem pg6Tf5 : buscar pg6M pg6T.b pg6T.mascara pg6T.t.a pg6T.d.x pg6T.da := by decide +kernel
private theorem pg6Tf6 : buscar pg6M pg6T.b pg6T.mascara pg6T.t.b pg6T.d.y pg6T.db := by decide +kernel
private theorem pg6Tf7 : enLetra pg6M pg6T.t pg6T.d 1 pg6T.uno := by decide +kernel
private theorem pg6Tf8 : enLetra pg6M pg6T.t pg6T.d 2 pg6T.dos := by decide +kernel
private theorem pg6Tf9 : enLetra pg6M pg6T.t pg6T.d 3 pg6T.tres := by decide +kernel
private theorem pg6Tf10 : porTres pg6M pg6T.t pg6T.v pg6T.d pg6T.separador := by decide +kernel
private theorem prodpg6T : Probada pg6M pg6T :=
  ⟨pg6Tf0,pg6Tf1,pg6Tf2,pg6Tf3,pg6Tf4,pg6Tf5,pg6Tf6,pg6Tf7,pg6Tf8,pg6Tf9,pg6Tf10⟩

private noncomputable def pg6Y0 : Coleccion Testigo := tomaTestigos% "datos/P14-6-0.ped"
private theorem okpg6Y0 : pg6Y0.todas
    (Testigo.ver columnas pg6F.carta pg6T.inicio sinGiros) := by decide +kernel

private noncomputable def pg6Y1 : Coleccion Testigo := tomaTestigos% "datos/P14-6-1.ped"
private theorem okpg6Y1 : pg6Y1.todas
    (Testigo.ver columnas pg6F.carta pg6T.inicio sinGiros) := by decide +kernel

private noncomputable def pg6Y2 : Coleccion Testigo := tomaTestigos% "datos/P14-6-2.ped"
private theorem okpg6Y2 : pg6Y2.todas
    (Testigo.ver columnas pg6F.carta pg6T.inicio sinGiros) := by decide +kernel

noncomputable def pg6Banco : Banco := (Coleccion.rama (bancoP pg6Y0) (Coleccion.rama (bancoP pg6Y1) (bancoP pg6Y2)))

theorem pg6Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg6M A 6) :
    Acredita (Excepcion A columnas) pg6Banco := by
  have a := listapg6F.menu reglaspg6G (M:=A) h
  have u := prodpg6T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (no_gira _) okpg6Y0) (acreditar (aceptaP z a u (no_gira _) okpg6Y1) (aceptaP z a u (no_gira _) okpg6Y2)))

#print axioms pg6Verificado

end Particion592.Nucleo.Caso14
