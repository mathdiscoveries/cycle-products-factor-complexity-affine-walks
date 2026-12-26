"""Iterate the decimal map and bound 1/log2(3/2) in exact integers."""
from ouropen_emit import Emitter


def main():
    out = Emitter()
    orbit = [5]
    while orbit[-1] not in orbit[:-1] and len(orbit) <= 4:
        x = orbit[-1]
        orbit.append(((x % 10) * x + 1) // 2 if x % 2 else x // 2)
    out.check('decimal_return', orbit == [5, 13, 20, 10, 5])
    for i, x in enumerate(orbit):
        out.emit(f'state{i}', x, note=f'Decimal iterate at time {i}')
    bits = ''.join(str(x % 2) for x in orbit[:-1])
    out.emit('parity', int(bits), tex=bits, note='Parity in time order')
    # 1/log2(3/2) lies in [k/10^4, (k+1)/10^4): compare 2^(10^4) with
    # powers of 3/2 in integers.
    k = 17095
    out.check('kappa_digits', 3**k < 2**(k + 10**4)
              and 3**(k + 1) > 2**(k + 1 + 10**4))
    out.emit('kappa', '1.7095', tex='1.7095',
             note='First digits of 1/log2(3/2), truncated')
    out.save()
    print('states', *orbit, 'parity block', bits)


if __name__ == '__main__':
    main()
