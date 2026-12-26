module WallAttach 0a594ae2cbfaa70b7e85f23cce479a76873baff6a9c44e8c047f489612758d5d
proc wallPick 4 rw---/rwadm efiInvoke efiVideoRange
flow wallPick Plan_wallPick
proc wallAttach 2 rw---/rwadm efiInvoke efiVideoRange wallPick
flow wallAttach Plan_wallAttach
cut wallAttach scan Plan_wallAttach_scan base w query buf n chosen
law wallUniqueChecked : WallUnique
module WallMode 72b29bf68c20abaa913960819a1b2bab2c3f20924c5124f08791e0612650527f
proc wallMode 2 -w---/rw--- efiPanel
flow wallMode Plan_wallMode
law wallExact : WallExact
proc efiWall 2 rw---/rwadm efiInvoke efiVideoRange wallAttach wallMode
flow efiWall Plan_efiWall
